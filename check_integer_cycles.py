"""Exact checks for the short-period proof. Standard library only.

All matrix entries are zero or one. Signed coefficients occur only after
whole matrix products have been evaluated. No certificate is an input.
"""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import comb, isqrt, prod


def check(value, *context):
    if not value:
        raise AssertionError(context)


def periodic(H, n, m):
    signs = Counter()
    for j in range(n+1):
        for subset in combinations(range(1, n+1), j):
            signs[H+j, (m+sum(subset)) % (H+j)] += (-1)**j
    return {a: c for a, c in signs.items() if c}


def signal(coeff, r):
    return sum(c for (d, phase), c in coeff.items() if r % d == phase)


def basic():
    trials = bad = 0
    for H, n in product(range(1, 14), range(13)):
        top = H*(n+1)
        for m in sorted({0, 1, top//2, top-1}):
            if m >= top:
                continue
            signs = periodic(H, n, m)
            check([signal(signs, r) for r in range(m+1)] == [0]*m+[1], H, n, m)
            trials += 1
        # At the first forbidden endpoint the extra quotient has no partner.
        check(signal(periodic(H, n, top), 0) == 1, H, n)
        bad += 1
    print("Periodic sums", trials, "sharp endpoint controls", bad)


def binomial(x, k):
    return comb(x, k) if x >= 0 else (-1)**k*comb(-x+k-1, k)


def short_trials(p, coeff):
    # Multivariate Newton expansion of F(x)-F(0), degree below p.
    # l is the nondecreasing tuple of chosen cycle types, allowing copies.
    # Individual copies get their own sets of internal vertices.
    weights = Counter()
    for k in range(1, p):
        for l in combinations_with_replacement(sorted(coeff), k):
            mul = Counter(l)
            weight = prod(binomial(coeff[t], a) for t, a in mul.items())
            if not weight:
                continue
            for j in range(k+1):
                for sample in combinations(l, j):
                    weights[sample] += (-1)**(k-j)*weight
    return {l: c for l, c in weights.items() if c}


def multiplicity(l, r):
    return sum(r % d == phase for d, phase in l)


def simultaneous():
    cases = survived = 0
    for p, m in [(2, 65), (3, 24), (4, 11), (5, 8), (6, 4)]:
        H = isqrt(m)+1
        z = short_trials(p, periodic(H, H-1, m))
        check(all(len(l) < p for l in z))
        basis = [(wt, [multiplicity(l, r) for r in range(m+1)])
                 for l, wt in z.items()]
        for k in range(p):
            for args in combinations_with_replacement(range(m+1), k):
                # Includes products whose total cost exceeds the needed cost.
                actual = sum(wt*prod(f[r] for r in args) for wt, f in basis)
                expect = int(k > 0 and all(r == m for r in args))
                check(actual == expect, p, m, args, actual)
                cases += 1
                survived += expect
    print("Simultaneous moments", cases, "nonzero", survived)


class Pair:
    """Two sparse square 0/1 matrices, using integer row-vector products."""

    def __init__(self):
        self.n = 0
        self.ones = set()

    def new(self):
        self.n += 1
        return self.n-1

    def edge(self, i, a, j):
        triple = (i, a, j)
        check(a in "01" and triple not in self.ones, triple)
        self.ones.add(triple)

    def interval(self, start, end, U, B, V, sample):
        left = start
        for a in U[:-1]:
            u = self.new()
            self.edge(left, a, u)
            left = u
        right = end
        for a in reversed(V[1:]):
            u = self.new()
            self.edge(u, a, right)
            right = u
        for d, phase in sample:
            cyc = [self.new() for _ in B*d]
            self.edge(left, U[-1], cyc[0])
            self.edge(cyc[phase*len(B)], V[0], right)
            for i, a in enumerate(B*d):
                self.edge(cyc[i], a, cyc[(i+1) % len(cyc)])

    def entries(self, source, dest, D):
        adj = [[[] for _ in range(self.n)] for _ in range(2)]
        for i, a, j in self.ones:
            adj[int(a)][i].append(j)
        stack = [("", {source: 1})]
        while stack:
            w, vector = stack.pop()
            if vector.get(dest):
                yield w, vector[dest]
            if len(w) < D:
                for ch, M in enumerate(adj):
                    out = defaultdict(int)
                    for i, v in vector.items():
                        for j in M[i]:
                            out[j] += v
                    if out:  # All descendants of a zero vector vanish.
                        stack.append((w+str(ch), out))


def joint(regions):
    left = "1"
    goal = left + "".join(U + B*m + V for _, U, B, V, m in regions)
    families = []
    for p, U, B, V, m in regions:
        check(len(U+V+B*m) < p*len(U+V))
        H = isqrt(m)+1
        families.append(short_trials(p, periodic(H, H-1, m)).items())
    total = Counter()
    support = set()
    pairs = size = 0
    for chosen in product(*families):
        for switch in (0, 1):
            pair = Pair()
            start = pair.new()
            last = pair.new()
            entry = last
            pair.edge(start, "0", last)
            if switch:
                pair.edge(start, left, last)
            weight = (2*switch-1)
            for (_, U, B, V, _), (sample, w) in zip(regions, chosen):
                new = pair.new()
                pair.interval(last, new, U, B, V, sample)
                last = new
                weight *= w
            # Extra feedback tests repeated visits. The exit is not absorbing.
            pair.edge(last, "0", entry)
            pairs += 1
            size = max(size, pair.n)
            for word, count in pair.entries(start, last, len(goal)):
                support.add(word)
                total[word] += weight*count
    actual = {w: c for w, c in total.items() if c}
    check(actual == {goal: 1}, actual, goal)
    print("Actual matrices", len(regions), "regions,", pairs, "pairs of order",
          size, "or smaller,", (2 << len(goal))-1, "words,", len(support),
          "before summation, one after:", goal)


def budgets():
    count = 0
    for p in range(2, 201):
        for h in {1, p//2, p-1, p}:
            for L in {32*p**5+1, 32*p**5+19*p, 2**(p+65)}:
                for margin in {(L+p-1)//p+4*p, (L+p-1)//p+12*p}:
                    m = (L-margin)//h
                    # Upper bounds on the size including entry and exit arrows.
                    H = isqrt(m)+1
                    cap = margin-2 + (p-1)*(h*(2*H-1)+2)
                    check(m >= 9*p**4 and cap <= L and p*cap <= 4*L, p, h, L)
                    count += 1
    print("Period budgets", count)


if __name__ == "__main__":
    basic()
    simultaneous()
    joint([(5, "10", "0", "1", 8)])
    joint([(4, "1", "0", "1", 4), (4, "0", "1", "0", 5)])
    joint([(4, "10", "01", "1", 4)])
    budgets()
    print("PASS")
