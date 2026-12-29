import FreeSeries

/-! Forgetting the two colours after exterior coefficient extraction
gives a finite list of ordinary words with integer coefficients. -/
namespace StarWords
open Lean.Grind MatrixWords MatrixWords.AL Slots
attribute [local instance] Ring.intCast
variable {n m : Nat} {K : Type} [CommRing K]

abbrev WordList := List (Word × Int)
def evaluate (P : WordList) (X : Family n K) : Mat n K :=
  fun i j => total (fun t => Int.cast t.2 * matrixWord X t.1 i j) P
def Twice (m : Nat) (P : WordList) :=
  ∀ t ∈ P, t.1.length=2*m ∧ (∀ a, t.1.count a = if a<m then 2 else 0)

namespace SlotList

theorem vanish (l k : List (Slots m)) (h : ¬l.Perm k) :
    Op.coeff k (wedge l)=0 := by
  induction l generalizing k with
  | nil =>
    cases k with
    | nil => exact False.elim (h (.refl _))
    | cons => rfl
  | cons a l ih =>
    apply pick_vanish
    intro b t pe
    by_cases e : a=b
    · subst b
      have z : ¬l.Perm t := fun q => h ((q.cons a).trans pe.symm)
      change _ * Op.coeff t (wedge l) = 0
      rw [ih t z,Int.mul_zero]
    · simp [e]

theorem ordered (m : Nat) :
    (order m).map number=List.range m++List.range m := by
  have e (b : Bool) : (row b m).map number = List.range m := by
    rw [Slots.row,List.map_map]
    apply List.ext_getElem
    · simp
    intro i h k
    simp [number,Slots.plain]
  rw [order,List.map_append,e,e]

def flatten (t : Token m) : Word × Int :=
  (t.1.map number,t.2*Op.coeff (order m) (wedge t.1))

def extract (P : Poly m) : WordList :=
  (P.filter (fun t => decide (t.1.Perm (order m)))).map flatten

theorem degree (P : Poly m) : Twice m (extract P) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  have hp := (_root_.of_decide_eq_true (List.mem_filter.mp hu).2).map number
  rw [ordered] at hp
  refine ⟨?_,?_⟩
  · simp only [flatten,hp.length_eq,List.length_append,List.length_range,Nat.two_mul]
  · intro a
    simp only [flatten,hp.count_eq,List.count_append,List.count_range]
    split <;> rfl

theorem extract_value (P : Poly m) (X : Family n Int) (i j : Fin n) :
    StarWords.evaluate (extract P) X i j = read (order m) (image P X) i j := by
  unfold extract StarWords.evaluate
  rw [tot_map,tot_filter]
  change _ = Op.coeff _ (sum (term X) P i j)
  rw [Sq.at_sum,Op.coeff,Op.sum_act]
  apply tot_congr;intro t _
  simp only [flatten,Int.cast_id,term,Op.mul_act,Op.int_act,← Op.coeff.eq_def,decide_eq_true_eq]
  split
  · grind
  · rename_i ne
    rw [vanish _ _ ne,Int.mul_zero]

def polynomial (m : Nat) := extract (raw m)
theorem represents (m : Nat) (X : Family n Int) (i j : Fin n) :
    StarWords.evaluate (polynomial m) X i j = formula (input m X) i j := by
  rw [polynomial,extract_value,image_raw]
  rfl

end SlotList
#print axioms SlotList.degree
#print axioms SlotList.represents
end StarWords
