import MatrixProducts
import SparseSums

/-!
Formal identities over any commutative semiring. The terms of a free
polynomial are given by a list of different words and a coefficient
function on these words. Zero coefficients are allowed. No homogeneity
assumption is made. Matrix entries are indexed by Fin n.
-/
namespace MatrixWords
open Lean.Grind
variable {n q k D : Nat} {K : Type} [CommSemiring K]
  {L : List Word} {c : Word → K} {w : Word} {i j : Fin n}

abbrev Mat (n : Nat) (K : Type) := Fin n → Fin n → K
abbrev Family (n : Nat) (K : Type) := Nat → Mat n K

def mmul (M N : Mat n K) : Mat n K :=
  fun i j => total (fun u => M i u * N u j) (List.finRange n)

def matrixWord (X : Family n K) : Word → Mat n K
  | [] => fun i j => if i = j then 1 else 0
  | a::v => mmul (X a) (matrixWord X v)

def evaluate (L : List Word) (c : Word → K) (X : Family n K) : Mat n K :=
  fun i j => total (fun v => c v * matrixWord X v i j) L

def asFamily (x : Edge (Fin n) → K) : Family n K :=
  fun a i j => x ⟨i,a,j⟩

theorem word_expansion (x : Edge (Fin n) → K) (i j : Fin n) (w : Word) :
    total (mon x) (expand i j w) = matrixWord (asFamily x) w i j := by
  induction w generalizing i with
  | nil =>
    rw [expand,matrixWord]
    by_cases h : i = j <;> simp [h,mon,Semiring.add_zero]
  | cons a w ih =>
    rw [expand,tot_join,matrixWord,mmul]
    apply tot_congr
    intro u _
    rw [tot_map]
    change total (fun es => x ⟨i,a,u⟩ * mon x es) (expand u j w) = _
    rw [tot_scale,ih]
    rfl

/-- Sparse generic matrix entry before collecting like terms. -/
def entry (L : List Word) (c : Word → K) (i j : Fin n) :
    Sparse (Edge (Fin n)) K :=
  L.flatMap fun v => (expand i j v).map fun es => (es,c v)

theorem entry_value (L : List Word) (c : Word → K) (i j : Fin n)
    (x : Edge (Fin n) → K) :
    value x (entry L c i j) = evaluate L c (asFamily x) i j := by
  rw [value,entry,tot_join,evaluate]
  apply tot_congr
  intro u _
  rw [tot_map]
  change total (fun es => c u * mon x es) (expand i j u) = _
  rw [tot_scale,word_expansion]

omit [CommSemiring K] in
theorem entry_degree (len : ∀ v ∈ L, v.length ≤ D) (c : Word → K) (i j : Fin n) :
    DegreeAtMost D (entry L c i j) := by
  intro s hs
  obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp hs
  obtain ⟨es,he,rfl⟩ := List.mem_map.mp h
  have eq := (mem_expand.mp he).2
  have le := len v hv
  rw [← eq] at le
  simpa only [Letters,List.length_map] using le

theorem entry_coeff (L : List Word) (c : Word → K) (i j : Fin n) (t : Triples n) :
    coeff t (entry L c i j) =
      total (fun v => total (fun _ => c v) (gather i j t v)) L := by
  rw [coeff,entry,tot_join]
  apply tot_congr
  intro v _
  rw [tot_map,gather,tot_filter]
  simp only [decide_eq_true_eq]

/-- The same definition would result from taking representatives of the
permutation classes of variable lists, by coeff_perm. -/
def FormalIdentity (n : Nat) (L : List Word) (c : Word → K) : Prop :=
  ∀ (i j : Fin n) (t : Triples n), coeff t (entry L c i j) = 0

def ScalarIdentity (n : Nat) (L : List Word) (c : Word → K) : Prop :=
  ∀ (X : Family n K) (i j : Fin n), evaluate L c X i j = 0

def Nonzero (L : List Word) (c : Word → K) : Prop := ∃ w ∈ L, c w ≠ 0

def Alphabet (q : Nat) (L : List Word) : Prop := ∀ w ∈ L, ∀ a ∈ w, a < q

def Limited (D : Nat) (L : List Word) : Prop := ∀ w ∈ L, w.length ≤ D

theorem least_nonzero (hn : Nonzero L c) :
    ∃ w ∈ L, c w ≠ 0 ∧ ∀ v ∈ L, c v ≠ 0 → w ≤ v := by
  induction L with
  | nil => obtain ⟨w,hw,_⟩ := hn; contradiction
  | cons a L ih =>
    by_cases tail : Nonzero L c
    · obtain ⟨w,hw,hc,small⟩ := ih tail
      by_cases first : c a ≠ 0 ∧ a ≤ w
      · refine ⟨a,List.mem_cons_self,first.1,?_⟩
        intro v hv nz
        rcases List.mem_cons.mp hv with rfl | hv
        · exact List.le_refl _
        · exact List.le_trans first.2 (small _ hv nz)
      · refine ⟨w,List.mem_cons_of_mem _ hw,hc,?_⟩
        intro v hv nz
        rcases List.mem_cons.mp hv with rfl | hv
        · exact (List.le_total _ _).resolve_right (fun h => first ⟨nz,h⟩)
        · exact small _ hv nz
    · obtain ⟨w,hw,hc⟩ := hn
      have eq := (List.mem_cons.mp hw).resolve_right (fun h => tail ⟨_,h,hc⟩)
      subst w
      refine ⟨a,List.mem_cons_self,hc,?_⟩
      intro v hv nz
      rw [(List.mem_cons.mp hv).resolve_right (fun h => tail ⟨_,h,nz⟩)]
      exact List.le_refl _

theorem coefficient_witness (hq : 2 ≤ q) (order : q^k ≤ n)
    (size : 4608*D ≤ (k+1)*n) (unique : L.Nodup)
    (alphabet : Alphabet q L) (len : Limited D L) (hn : Nonzero L c) :
    ∃ (i j : Fin n) (t : Triples n) (w : Word),
      w ∈ L ∧ c w ≠ 0 ∧ coeff t (entry L c i j) = c w := by
  obtain ⟨w,hw,nz,small⟩ := least_nonzero hn
  obtain ⟨i,j,t,one,higher⟩ := triangular_minor hq order size (len _ hw) (alphabet _ hw)
  refine ⟨i,j,t,w,hw,nz,?_⟩
  rw [entry_coeff]
  have lower (v) (hv : v ∈ L) (ne : v ≠ w) :
      total (fun _ => c v) (gather i j t v) = 0 := by
    by_cases hc : c v = 0
    · exact tot_zero (fun _ _ => hc)
    · have h := (List.le_iff_lt_or_eq.mp (small _ hv hc)).resolve_right (Ne.symm ne)
      rw [higher v h,total_nil]
  rw [tot_single _ unique hw lower,one,total_cons,total_nil,Semiring.add_zero]

/-- Uniform lower bound for a nonzero formal matrix identity.
There are no conditions on the characteristic or on the size of K. -/
theorem formal_degree (hq : 2 ≤ q) (order : q^k ≤ n)
    (unique : L.Nodup) (alphabet : Alphabet q L) (len : Limited D L)
    (hn : Nonzero L c) (pi : FormalIdentity n L c) : (k+1)*n < 4608*D := by
  apply Classical.byContradiction
  intro h
  obtain ⟨i,j,t,w,_,nz,eq⟩ :=
    coefficient_witness hq order (by omega) unique alphabet len hn
  exact nz (eq.symm.trans (pi i j t))

#print axioms entry_value
#print axioms entry_coeff
#print axioms coefficient_witness
#print axioms formal_degree
end MatrixWords
