import PrivateCircuits

/-!
A concrete path on ranked vertices. Positive levels always count down.
Allowed departures are drawn from the same or later zones of one name.
-/
namespace MatrixWords
variable {K : Type}

abbrev Catalog (K : Type) := K → Table

def atRow (T : Catalog K) (p : Port K) (w : Word) :=
  Site.main p.1 w.length (p.2 + rank (T p.1) w)

@[simp] theorem at_empty (T : Catalog K) (p : Port K) : atRow T p [] = gate p := by
  simp [atRow, gate]

def lane (T : Catalog K) (p : Port K) : Word → Trace K
  | [] => []
  | a::u => ⟨atRow T p (a::u),a,atRow T p u⟩ :: lane T p u

variable {T : Catalog K} {p q : Port K} {e : Step K} {w : Word}

@[simp] theorem lane_word (T : Catalog K) (p : Port K) (w : Word) :
    Letters (lane T p w) = w := by
  induction w with
  | nil => rfl
  | cons a x ih => exact congrArg (List.cons a) ih

@[simp] theorem lane_length (T : Catalog K) (p : Port K) (w : Word) :
    (lane T p w).length = w.length := by
  simpa only [Letters, List.length_map] using congrArg List.length (lane_word T p w)

theorem lane_walk (T : Catalog K) (p : Port K) (w : Word) :
    Walk (atRow T p w) (lane T p w) (gate p) := by
  induction w with
  | nil => rw [at_empty]; exact .nil _
  | cons a x ih => exact .cons rfl ih

theorem mem_lane (he : e ∈ lane T p w) :
    ∃ a u, u.length < w.length ∧
      e = ⟨atRow T p (a::u),a,atRow T p u⟩ ∧
      (occurs (T p.1) w → occurs (T p.1) (a::u)) := by
  induction w with
  | nil => simp [lane] at he
  | cons a x ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨a,x,Nat.lt_succ_self _,rfl,id⟩
    · obtain ⟨b,v,lt,rfl,ho⟩ := ih he
      exact ⟨b,v,Nat.lt_succ_of_lt lt,rfl,fun h => ho (occurs_tail h)⟩

def Allowed (T : Catalog K) (p : Port K) (e : Step K) : Prop :=
  ∀ t j, e.src = Site.main p.1 (t+1) j →
    ∃ (r : Port K) (v : Word),
      r.1 = p.1 ∧ p.2 ≤ r.2 ∧ v.length = t ∧ occurs (T r.1) (e.sym::v) ∧
      e.src = atRow T r (e.sym::v) ∧ e.dst = atRow T r v

theorem lane_allowed (he : e ∈ lane T q w) (hw : occurs (T q.1) w)
    (hz : q.1 = p.1 → p.2 ≤ q.2) : Allowed T p e := by
  obtain ⟨a,u,_,rfl,ho⟩ := mem_lane he
  intro t j eq
  simp only [atRow,List.length_cons,Site.main.injEq,Nat.succ.injEq] at eq
  exact ⟨q,u,eq.1,hz eq.1,eq.2.1,ho hw,rfl,rfl⟩

theorem gate_allowed {x : Port K} (h : e.src = gate x) : Allowed T p e := by
  intro t j eq
  simp [h,gate] at eq

theorem ring_allowed (h : region q e.src) : Allowed T p e := by
  intro t j eq
  rw [eq] at h
  have := region_level h
  omega

def decode (key : K) (j : Nat) : Word → List Nat → Trace K
  | a::xs, i::is =>
      ⟨.main key (xs.length+1) j,a,.main key xs.length i⟩ :: decode key i xs is
  | _, _ => []

theorem decode_targets (T : Catalog K) (p : Port K) (x : Word) :
    decode p.1 (p.2 + rank (T p.1) x) x (targets (T p.1) p.2 x) = lane T p x := by
  induction x with
  | nil => rfl
  | cons a x ih => exact congrArg (List.cons _) ih

/-- Truncate a competing walk at its next gate. No independence or
disjointness of its edges is assumed. -/
theorem read_route {n j : Nat} {es : Trace K} {z : Site K}
    (enough : n ≤ es.length)
    (walk : Walk (.main p.1 n j) es z)
    (ok : ∀ e ∈ es, Allowed T p e)
    (base : n = 0 → p.2 ≤ j) :
    ∃ (x : Word) (js : List Nat), x.length = n ∧ Route (T p.1) p.2 j x js ∧
      es.take n = decode p.1 j x js ∧ Letters (es.take n) = x := by
  induction n generalizing j es with
  | zero => exact ⟨[],[],rfl,.stop (base rfl),by simp [decode],by simp [Letters]⟩
  | succ n ih =>
    cases es with
    | nil => simp at enough
    | cons e l =>
      cases walk with
      | cons src tail =>
        obtain ⟨r,v,hr,hb,hv,ho,hs,hd⟩ := ok e (by simp) n j src
        simp only [atRow,hr] at hd hs
        rw [hr] at ho
        have hj : j = r.2 + rank (T p.1) (e.sym::v) :=
          (Site.main.inj (src.symm.trans hs)).2.2
        rw [hd,hv] at tail
        obtain ⟨x,js,hx,path,equal,lab⟩ := ih (by simpa using enough)
          tail (fun f hf => ok f (List.mem_cons_of_mem _ hf)) (by omega)
        subst j
        refine ⟨e.sym::x,(r.2+rank (T p.1) v)::js, by simp [hx],
          .step hb ho (hv.trans hx.symm) path, ?_, ?_⟩
        · rw [List.take_succ_cons, equal, decode, hx]
          have hEdge : e = ⟨.main p.1 (n+1) (r.2+rank (T p.1) (e.sym::v)),e.sym,
              .main p.1 n (r.2+rank (T p.1) v)⟩ := by
            rw [← src, ← hv, ← hd]
          exact congrArg (fun f => f :: _) hEdge
        · rw [List.take_succ_cons]
          exact congrArg (List.cons e.sym) lab

theorem interior_max {es : Trace K} {z : Site K}
    (hw : occurs (T p.1) w) (enough : w.length ≤ es.length)
    (walk : Walk (atRow T p w) es z) (ok : ∀ e ∈ es, Allowed T p e) :
    es.take w.length = lane T p w ∨ Letters (es.take w.length) < w := by
  obtain ⟨x,js,hlen,route,hcode,letters⟩ := read_route enough walk ok (by omega)
  rcases comparison route hw hlen (Nat.le_refl _) with h | ⟨rfl,_,hjs⟩
  · exact Or.inr (letters.symm ▸ h)
  · left
    rw [hcode, hjs, decode_targets]

#print axioms interior_max
end MatrixWords
