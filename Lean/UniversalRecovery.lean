import IntegralRows

/-!
A finite, signed list of binary evaluations reconstructs a specified
coefficient simultaneously in all commutative rings. Consequently
no nonzero polynomial of the stated degree can vanish on all the
binary tuples. We include the specialization to unrestricted tuples.
-/
namespace MatrixWords.Binary
open Lean.Grind
attribute [local instance] Ring.intCast

variable {n q k D : Nat} {K : Type} [CommRing K]
  {L : List Word} {c : Word → K} {w : Word} {f : Series}

def castFamily (K : Type) [CommRing K] (M : Family n Int) : Family n K :=
  fun a i j => (Int.cast (M a i j) : K)

theorem cast_total {A : Type} (g : A → Int) (l : List A) :
    (Int.cast ((total g l : Int)) : K) = total (fun i => (Int.cast (g i) : K)) l := by
  induction l with
  | nil => exact Ring.intCast_zero
  | cons a l ih =>
    simp only [total_cons,Ring.intCast_add,ih]

theorem cast_word (M : Family n Int) (w : Word) (i j : Fin n) :
    (Int.cast (matrixWord M w i j) : K) = matrixWord (castFamily K M) w i j := by
  induction w generalizing i with
  | nil =>
    by_cases eq : i = j <;> simp [matrixWord,eq,Ring.intCast_zero,Ring.intCast_one]
  | cons a v ih =>
    rw [matrixWord,matrixWord,mmul,mmul,cast_total]
    apply tot_congr
    intro u _
    rw [Ring.intCast_mul,ih]
    rfl

structure Probe (n : Nat) where
  M : Family n Int
  row : Fin n
  col : Fin n
  binary : Bits M
  sign : Int
  unit : sign = 1 ∨ sign = -1

def Probe.flip (t : Probe n) : Probe n :=
  {t with sign := -t.sign, unit := by have := t.unit; omega}

def measurement (L : List Word) (c : Word → K) (t : Probe n) :=
  (Int.cast (t.sign) : K) * evaluate L c (castFamily K t.M) t.row t.col

def functional (L : List Word) (c : Word → K) (f : Series) :=
  total (fun w => c w * (Int.cast (f w) : K)) L

theorem functional_sub (L : List Word) (c : Word → K) (f g : Series) :
    functional L c (minus f g) = functional L c f - functional L c g := by
  unfold functional minus
  induction L with
  | nil => simp only [total_nil]; grind
  | cons w L ih =>
    simp only [total_cons,Ring.intCast_sub]
    grind

theorem flip_sum (L : List Word) (c : Word → K) (ts : List (Probe n)) :
    total (measurement L c) (ts.map Probe.flip) = -total (measurement L c) ts := by
  induction ts with
  | nil => simp only [List.map_nil,total_nil]; grind
  | cons t ts ih =>
    rw [List.map_cons,total_cons,total_cons,ih]
    have neg : measurement L c t.flip = -measurement L c t := by
      simp only [measurement,Probe.flip,Ring.intCast_neg]
      grind
    rw [neg]; grind

theorem Span.formula (h : Span (Row n) f) :
    ∃ ts : List (Probe n), ∀ (K : Type) [CommRing K] (L : List Word) (c : Word → K),
      total (measurement L c) ts = functional L c f := by
  induction h with
  | zero =>
    refine ⟨[],?_⟩
    intro K _ L c
    rw [total_nil]
    symm
    exact tot_zero (fun w _ => by rw [originVec,Ring.intCast_zero,Semiring.mul_zero])
  | basic h =>
    obtain ⟨M,i,j,bits,rfl⟩ := h
    refine ⟨[⟨M,i,j,bits,1,Or.inl rfl⟩],?_⟩
    intro K _ L c
    simp only [total_cons,total_nil,measurement,Ring.intCast_one,Semiring.one_mul,
      Semiring.add_zero,evaluate,functional,cast_word]
  | sub _ _ ih ij =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := ij
    refine ⟨s ++ t.map Probe.flip,?_⟩
    intro K _ L c
    rw [tot_append,flip_sum,hs,ht,functional_sub,Ring.sub_eq_add_neg]

theorem recover_coefficient (hq : 2 ≤ q) (order : q^k ≤ n) (size : 4096*D ≤ (k+1)*n)
    (unique : L.Nodup) (alphabet : Alphabet q L) (len : Limited D L) (hw : w ∈ L) :
    ∃ ts : List (Probe n), ∀ (K : Type) [CommRing K] (c : Word → K),
      total (measurement L c) ts = c w := by
  obtain ⟨f,sf,eq⟩ := integral_rows hq order size unique alphabet len
    (fun v => if v=w then 1 else 0)
  obtain ⟨ts,formula⟩ := sf.formula
  refine ⟨ts,?_⟩
  intro K _ c
  rw [formula,functional,tot_single _ unique hw]
  · rw [eq _ hw,if_pos rfl,Ring.intCast_one,Semiring.mul_one]
  · intro v hv ne
    rw [eq _ hv,if_neg ne,Ring.intCast_zero,Semiring.mul_zero]

def BinaryIdentity (n : Nat) (L : List Word) (c : Word → K) : Prop :=
  ∀ (X : Family n K), (∀ a i j, X a i j = 0 ∨ X a i j = 1) →
    ∀ (i j : Fin n), evaluate L c X i j = 0

theorem binary_witness (hq : 2 ≤ q) (order : q^k ≤ n) (size : 4096*D ≤ (k+1)*n)
    (unique : L.Nodup) (alphabet : Alphabet q L) (len : Limited D L) (hn : Nonzero L c) :
    ∃ (M : Family n Int) (i j : Fin n), Bits M ∧ evaluate L c (castFamily K M) i j ≠ 0 := by
  obtain ⟨w,hw,nz⟩ := hn
  obtain ⟨ts,h⟩ := recover_coefficient hq order size unique alphabet len hw
  apply Classical.byContradiction
  intro bad
  apply nz
  rw [← h K c]
  apply tot_zero
  intro t _
  have zero : evaluate L c (castFamily K t.M) t.row t.col = 0 :=
    Classical.byContradiction (fun ne => bad ⟨_,_,_,t.binary,ne⟩)
  rw [measurement,zero,Semiring.mul_zero]

theorem cast_bits {M : Family n Int} (h : Bits M) (a : Nat) (i j : Fin n) :
    castFamily K M a i j = 0 ∨ castFamily K M a i j = 1 := by
  unfold castFamily
  rcases h a i j with he|he
  · exact Or.inl (by rw [he,Ring.intCast_zero])
  · exact Or.inr (by rw [he,Ring.intCast_one])

theorem binary_degree (hq : 2 ≤ q) (order : q^k ≤ n)
    (unique : L.Nodup) (alphabet : Alphabet q L) (len : Limited D L)
    (hn : Nonzero L c) (pi : BinaryIdentity n L c) : (k+1)*n < 4096*D := by
  apply Classical.byContradiction
  intro h
  obtain ⟨M,i,j,bits,ne⟩ := binary_witness hq order (by omega) unique alphabet len hn
  exact ne (pi _ (cast_bits bits) i j)

theorem unrestricted_degree (hq : 2 ≤ q) (order : q^k ≤ n)
    (unique : L.Nodup) (alphabet : Alphabet q L) (len : Limited D L)
    (hn : Nonzero L c) (pi : ScalarIdentity n L c) : (k+1)*n < 4096*D :=
  binary_degree hq order unique alphabet len hn (fun X _ => pi X)

#print axioms recover_coefficient
#print axioms binary_witness
#print axioms binary_degree
#print axioms unrestricted_degree
end MatrixWords.Binary
