"""Independent finite tests for the zero-one matrix identity bound.

The small Euler test starts from the actual edges. The comparison oracle
does not use rank inequalities: it maximizes over every available outgoing
edge at each layer. The trace test computes with zero-one transfers and
interpolates on the full grid in a small field.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations_with_replacement, product
from random import Random


def check(h):
    if not h:
        raise AssertionError("zero-one test failed")


@dataclass(frozen=True)
class Part:
    z: int
    w: tuple
    name: object = None


def build(parts, p, R, f, J):
    G, A = J*p+1, 2*(R+J*J*p+1)
    tags, seen, zones, clocks = {}, set(), defaultdict(set), {}
    ends, ext = defaultdict(set), defaultdict(set)
    for i, piece in enumerate(parts):
        k, z, w = piece.name, piece.z, piece.w
        check(w and (not i or z >= parts[i-1].z))
        if k is None:
            continue
        check(2 <= len(w) <= J and parts[i+1].z == z)
        eta = tags[i] = parts[i+1].w[:f]
        check(len(eta) == f and (z,k,eta) not in seen)
        seen.add((z,k,eta))
        zones[k].add(z)
        for t in range(1,len(w)):
            ends[k,t].add(w[-t:])
            ext[k,t].add(w[-t:]+eta)
    for k,Z in zones.items():
        for j,z in enumerate(sorted(Z)):
            clocks[k,z] = j+G*(z//R)
    for E in (ends,ext):
        for key, vals in list(E.items()):
            check(len(vals) <= p)
            E[key] = {s:r for r,s in enumerate(sorted(vals))}
    adj = defaultdict(list)
    word, vertices, probes = [], [("gate",0)], []
    for i, piece in enumerate(parts):
        k,z,w = piece.name,piece.z,piece.w
        for a,x in enumerate(w):
            t = len(w)-a-1
            if not t:
                dest = ("gate",i+1)
            elif k is None:
                dest = ("private",i,t)
            else:
                s = w[-t:]
                val = A*ends[k,t][s] + (J+1-t)*ext[k,t][s+tags[i]]
                dest = ("shared",k,t,clocks[k,z]+val)
                probes.append((i,s,dest))
            adj[vertices[-1]].append((x,dest,i))
            vertices.append(dest)
            word.append(x)
    triples = list(zip(vertices,word,vertices[1:]))
    check(len(set(triples)) == len(word))
    return tuple(word),tuple(vertices),adj,probes,tags,clocks


def euler(w,v):
    # Each step has its own Boolean variable. Only the triples are used.
    adj = defaultdict(list)
    for i,(x,a,y) in enumerate(zip(v,w,v[1:])):
        adj[x].append((a,y,1<<i))

    @lru_cache(None)
    def recur(x,avail):
        if not avail:
            return (), int(x == v[-1]), int(x == v[-1])
        top, ways, count = (), 0, 0
        for a,y,bit in adj[x]:
            if avail & bit:
                u,k,c = recur(y,avail^bit)
                count += c
                if k:
                    found = (a,)+u
                    if not ways or found > top:
                        top,ways = found,k
                    elif found == top:
                        ways += k
        return top,ways,count

    best,n,total = recur(v[0],(1<<len(w))-1)
    recur.cache_clear()
    check(best == w and n == 1)
    return total


def small():
    # Two shared pieces per zone. Same last letter, complementary tags.
    # Collisions of tagged suffixes separated by two zones are common.
    data = Counter()
    for spec in product(range(4),repeat=6):
        parts = []
        for z,g in enumerate(spec):
            a,b = g//2,g%2
            parts.extend([Part(z,(a,0),0),Part(z,(b,0),0),Part(z,(1-b,))])
        w,v,_,_,_,_ = build(parts,2,8,1,2)
        total = euler(w,v)
        data["instances"] += 1
        data["multiple"] += int(total>1)
        data["trails"] += total
        data["length"] = len(w)
    check(data["multiple"] > 0)
    print("Euler",dict(data),flush=True)


def probe(parts, p, R, f, J):
    w,v,adj,probes,tags,clk = build(parts,p,R,f,J)
    stats = Counter()
    stats["letters"] = len(w)
    stats["shared_sources"] = sum(1 for x in adj if len(adj[x])>1)
    stats["same_letter_split"] = sum(1 for x,arcs in adj.items()
        if len({a for a,_,_ in arcs})<len(arcs))
    stats["group_overlap"] = sum(1 for x,arcs in adj.items()
        if len({parts[i].z//R for _,_,i in arcs})>1)

    @lru_cache(None)
    def optimize(start, threshold):
        # Compute the best full spelling and all possible final gates
        # on a tie, allowing even repeated use of available departures.
        win,ends,count = None, Counter(),0
        for a,y,i in adj[start]:
            z,k = parts[i].z, parts[i].name
            if clk[k,z] < threshold:
                continue
            if y[0] == "gate":
                u,T,c = (), Counter({i:1}), 1
            else:
                u,T,c = optimize(y,threshold)
            if c:
                val = (a,)+u
                if win is None or val>win:
                    win,ends,count = val,Counter(T),c
                elif val==win:
                    ends.update(T)
                    count += c
        return win,ends,count

    for i,s,x in probes:
        k,z = parts[i].name,parts[i].z
        b = clk[k,z]
        u,ends,count = optimize(x,b)
        check(u==s and ends[i]==1 and sum(ends.values())==count)
        # Uniqueness at wrong gates is *not* required and can fail.
        if count>len(ends):
            stats["multiple_at_wrong_gate"] += 1
        for j in set(ends)-{i}:
            check(tags[j]<tags[i] and parts[j].z//R == z//R)
            stats["wrong_gate"] += 1
        v2,_,_ = optimize(x,b-R)
        check(v2==s)
        if any(clk[k,parts[j].z] < b and clk[k,parts[j].z] >= b-R
               for _,_,j in adj[x]):
            stats["older_allowed"] += 1
        stats["suffixes"] += 1
    optimize.cache_clear()
    return stats

def dense():
    # A dictionary with both tied and untied suffixes. Zone usage is
    # deliberately irregular. J can be the actual maximum length.
    rng = Random(132912)
    stats = Counter()
    for p in (2,3,4):
        for J in (3,5,7):
            R = 4*p*J+7
            parts = []
            tags = list(product(range(2),repeat=2))[:p]
            table = {k:[tuple(rng.randrange(2) for _ in range(J-1))
                        for _ in range(p)] for k in range(3)}
            for k in table:
                table[k][0] = (0,)*(J-1)
                table[k][1] = (1,)+(0,)*(J-2)
            for z in range(950):
                for k in range(3):
                    if k and rng.randrange(4)==0:
                        continue
                    for a in rng.sample(range(p),p):
                        body = table[k][a]
                        parts.append(Part(z,(rng.randrange(2),)+body,k))
                        parts.append(Part(z,tags[a]))
            stats.update(probe(parts,p,R,2,J))
            stats["instances"] += 1
    print("Layer maxima",dict(stats),flush=True)
    check(all(stats[s] for s in ("same_letter_split","older_allowed",
                                "wrong_gate","group_overlap")))

def field_tables(l,s,mod):
    # Integers encode polynomials in the basis 1,x,...,x^(s-1),
    # constant coefficient first. The monic modulus has lower part mod.
    q = l**s

    def plus(a,b):
        return sum(((a//l**j+b//l**j)%l)*l**j for j in range(s))

    def times(a,b):
        c = 0
        while b:
            for _ in range(b%l):
                c = plus(c,a)
            b //= l
            a *= l
            lead,a = divmod(a,q)
            for _ in range((-lead)%l):
                a = plus(a,mod)
        return c

    add = [[plus(a,b) for b in range(q)] for a in range(q)]
    mul = [[times(a,b) for b in range(q)] for a in range(q)]
    check(all(1 in row for row in mul[1:]))
    pw = [[1] for _ in range(q)]
    for i in range(q):
        for a in range(q):
            pw[a].append(mul[pw[a][-1]][a])
    tr = []
    for x in range(q):
        z = 0
        for j in range(s):
            z = add[z][pw[x][l**j]]
        tr.append(z)
    check(all(0<=t<l for t in tr))
    return q,add,mul,pw,tr


def tiny_trace(l,s,mod,p,m):
    q,add,mul,pw,tr = field_tables(l,s,mod)
    N = q-1
    check(s>p-1 and m*l**(p-1)<N)
    tuples = [e for t in range(p) for e in combinations_with_replacement(range(m+1),t)
              if sum(e)<=m]
    accum = dict.fromkeys(tuples,0)
    basis = [l**i for i in range(s)]
    exit_row = [tr[u] for u in basis]
    no_beta, power = 0, 0
    for a in range(1,q):
        x = pw[a][(-m)%N]
        no_beta = add[no_beta][mul[x][tr[a]]]
        # Each scalar k in the multiplication array counts k parallel
        # two-step binary paths. Construct the two incidence maps.
        paths = [(i,j) for i,u in enumerate(basis) for j,v in enumerate(basis)
                 for _ in range((mul[a][u]//v)%l)]
        for b in range(1,q):
            vec = [(b//u)%l for u in basis]
            vals = []
            for r in range(m+1):
                z = sum(xi*yi for xi,yi in zip(vec,exit_row))%l
                check(z==tr[mul[b][pw[a][r]]])
                vals.append(z)
                mid = [vec[i] for i,j in paths]
                vec = [0]*s
                for z,(_,j) in zip(mid,paths):
                    vec[j] = (vec[j]+z)%l
            wt = mul[x][pw[b][N-1]]
            # N^2 is 1 modulo l, so no further normalization.
            for e in tuples:
                val = 1
                for r in e:
                    val = (val*vals[r])%l
                accum[e] = add[accum[e]][mul[wt][val]]
            power += m+1
    for e in tuples:
        if sum(e)<m or len(e)==1:
            check(accum[e] == int(e==(m,)))
    if l==m:
        # Without beta the shorter word, one turn, contaminates alpha^l.
        check(no_beta != 0)
    direct = sum(1 for e in tuples if sum(e)<m)
    return Counter(cases=1,grid=N*N,scalar_transfers=power,
                   strict_tests=direct,first=1,wrong_without_beta=int(l==m))


def carry_tests():
    cnt = Counter()
    for l in (2,3,5,7):
        for s in range(2,9):
            N = l**s-1
            for t in range(1,s):
                for digits in combinations_with_replacement(range(s),t):
                    cnt["sums"] += 1
                    if sum(l**j for j in digits)%N != 1:
                        continue
                    check(all((-j)%s<t for j in digits))
                    cnt["beta"] += 1
                    for rs in product(range(3),repeat=t):
                        x = sum(r*l**j for r,j in zip(rs,digits))%N
                        cnt["residues"] += 1
                        if x*l**t<N:
                            check(x<=sum(rs))
                            cnt["small"] += 1
    print("Cyclic carries",dict(cnt),flush=True)


def trace_tests():
    data = Counter()
    for m in (2,4,7):
        data.update(tiny_trace(2,6,3,4,m))  # x^6+x+1
    for m in (3,5):
        data.update(tiny_trace(3,4,5,3,m))  # x^4+x+2
    print("Interpolation",dict(data),flush=True)

def joint():
    # All entries are either 0 or 1. A plane contains one bit per actual
    # pair of field elements. The graph has a feedback edge, allowing a
    # second visit at lengths still within the requested degree bound.
    s,m = 6,4
    q,_,mul,pw,tr = field_tables(2,s,3)
    N = q-1
    pairs = list(product(range(1,q), repeat=2))
    mask = (1<<len(pairs))-1

    def plane(g):
        v = 0
        for h,(a,b) in enumerate(pairs):
            v |= (g(a,b)&1)<<h
        return v

    weights = [plane(lambda a,b: mul[pw[a][N-m]][pw[b][N-1]]>>i) for i in range(s)]
    size = 4+3*s
    start,left,exit_node,finish = range(4)
    entry,turn,half = 4,4+s,4+2*s
    edges = [[],[]]
    edges[0].extend([(start,left,mask),(exit_node,finish,mask),(finish,start,mask)])
    for i in range(s):
        edges[0].append((left,entry+i,plane(lambda a,b:b>>i)))
        edges[1].append((entry+i,turn+i,mask))
        edges[0].append((half+i,turn+i,mask))
        if tr[1<<i]:
            edges[1].append((turn+i,exit_node,mask))
        for j in range(s):
            edges[0].append((turn+i,half+j,plane(lambda a,b:mul[a][1<<i]>>j)))
    goal = "101"+"00"*m+"10"
    seen = {}
    visits = 0

    def step(v,w,indicator):
        nonlocal visits
        visits += 1
        if v[finish]:
            seen[w] = seen.get(w,0)^v[finish]
        if len(w)==len(goal):
            return
        for a in range(2):
            out = [0]*size
            for i,j,P in edges[a]:
                out[j] ^= v[i]&P
            if a and indicator:
                out[left] ^= v[start]
            step(out,w+str(a),indicator)

    for h in (0,1):
        step([mask]+[0]*(size-1),"",h)
    final = {w:sum(((v&test).bit_count()%2)<<i for i,test in enumerate(weights))
             for w,v in seen.items()}
    check({w:x for w,x in final.items() if x}=={goal:1})
    # A double visit survives edge inclusion and exclusion before the
    # interpolation, so it really is tested in the multiplication.
    check(any(seen.get(x,0) for x in ("10110000110","10110010110")))
    print("Joint zero-one test",size,len(pairs)*2,visits//2,len(goal),
          sum(bool(y) for y in seen.values()),goal,flush=True)


if __name__=="__main__":
    small()
    carry_tests()
    trace_tests()
    joint()
    dense()
    print("PASS")
