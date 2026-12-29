import ExteriorTerms

/-! The same geometric series as in the free polynomial. The bound
comes from the number of slots, independently of the matrix order. -/
namespace StarWords.SlotList
open Lean.Grind MatrixWords MatrixWords.AL Slots
variable {n m a b : Nat} {P Q : Poly m}

def power (P : Poly m) : Nat → Poly m
  | 0 => one m
  | k+1 => prod (power P k) P
def series (P : Poly m) (t : Nat) := (List.range t).flatMap (power P)
def Active (P : Poly m) (a : Nat) :=
  ∀ u ∈ P, u.1 ⊆ order m ∧ a ≤ u.1.length

theorem Active.add (p : Active P a) (q : Active Q a) : Active (P++Q) a := by
  intro u h
  rcases List.mem_append.mp h with k|k
  · exact p _ k
  · exact q _ k
theorem Active.neg (p : Active P a) : Active (opp P) a := by
  intro u h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  exact p v hv

theorem Active.weaken (p : Active P a) (h : b≤a) : Active P b :=
  fun u hu => ⟨(p u hu).1,Nat.le_trans h (p u hu).2⟩

theorem Active.mul (p : Active P a) (q : Active Q b) : Active (prod P Q) (a+b) := by
  intro v hv
  obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hv
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  obtain ⟨u,e⟩ := p _ ht
  obtain ⟨w,f⟩ := q _ hs
  constructor
  · intro i hi
    exact (List.mem_append.mp hi).elim (@u i) (@w i)
  · simp only [join,List.length_append]
    omega

theorem Active.power (p : Active P 1) (k : Nat) : Active (SlotList.power P k) k := by
  induction k with
  | zero =>
    intro t ht
    simp only [SlotList.power,one,List.mem_singleton] at ht
    subst t;simp
  | succ k ih => exact ih.mul p

theorem ordinary (b : Bool) (m : Nat) : Active (letters b m) 1 := by
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  refine ⟨?_,Nat.le_refl _⟩
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  have e : plain b i ∈ row b m := List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  cases b
  · exact List.mem_append_left _ e
  · exact List.mem_append_right _ e

theorem Active.zero (p : Active P (2*m+1)) (X : Family n Int) :
    image P X=0 := by
  apply sum_zero
  intro t ht
  have z : wedge t.1=0 := by
    apply Op.ext;intro f l
    rw [Op.zero_act]
    apply Classical.byContradiction
    intro nz
    have nd := (atoms_skew (Y:=@Op.basis (Slots m) _) Op.basis_odd f l).nodup nz
    have e := bound_distinct nd (p t ht).1
    rw [len_order] at e
    have := (p t ht).2;omega
  apply Sq.ext;intro i j
  simp only [term,z,Semiring.mul_zero,Sq.at_zero]

theorem image_power (P : Poly m) (X : Family n Int) (k : Nat) :
    image (power P k) X = image P X ^ k := by
  induction k with
  | zero => rw [power,image_one,Semiring.pow_zero]
  | succ k ih => rw [power,image_prod,ih,Semiring.pow_succ]

theorem image_series (P : Poly m) (X : Family n Int) (t : Nat) :
    image (series P t) X = geo t (image P X) := by
  unfold image series geo
  rw [sum_join]
  apply sum_eq;intro j _
  exact image_power P X j

theorem inverse (p : Active P 1) (X : Family n Int) {U : Box n (Slots m)}
    (h : U*(1-image P X)=1) : image (series P (2*m+1)) X=U := by
  have z := (p.power (2*m+1)).zero X
  rw [image_power] at z
  rw [image_series]
  calc
    _ = (U*(1-image P X))*geo (2*m+1) (image P X) := by rw [h,Semiring.one_mul]
    _ = U := by rw [Semiring.mul_assoc,geo_left,z];grind

def plus (m : Nat) :=
  series (letters false m ++ prod (letters true m) (letters true m)) (2*m+1)
def minus (m : Nat) :=
  series (opp (letters false m) ++ prod (letters true m) (letters true m)) (2*m+1)

def raw (m : Nat) : Poly m :=
  let y := letters true m
  let g := plus m
  g ++ prod (prod (prod y g) y) g ++ opp (prod (prod (prod y g) (minus m)) y)

theorem image_plus (X : Family n Int) (m : Nat) :
    image (plus m) X = resolvent (axis false (input m X)) (axis true (input m X)) := by
  have x := ordinary false m
  have y := ordinary true m
  apply inverse (x.add ((y.mul y).weaken (by decide)))
  rw [image_add,image_prod,image_letters,image_letters]
  rw [show (1:Box n (Slots m))-(axis false (input m X)+axis true (input m X)*axis true (input m X))
    =invG (axis false (input m X)) (axis true (input m X)) by unfold invG;grind]
  exact (axis_odd _ _).both_right (axis_odd _ _)

theorem image_minus (X : Family n Int) (m : Nat) :
    image (minus m) X = reverseG (axis false (input m X)) (axis true (input m X)) := by
  have x := ordinary false m
  have y := ordinary true m
  rw [← Hom.flip]
  apply inverse (x.neg.add ((y.mul y).weaken (by decide)))
  rw [image_add,image_prod,image_neg,image_letters,image_letters]
  rw [show (1:Box n (Slots m))-(-axis false (input m X)+axis true (input m X)*axis true (input m X))
    =invG (-axis false (input m X)) (axis true (input m X)) by unfold invG;grind]
  exact (axis_odd _ _).neg.both_right (axis_odd _ _)

theorem image_raw (X : Family n Int) (m : Nat) :
    image (raw m) X=expression (axis false (input m X)) (axis true (input m X)) := by
  simp only [raw,image_add,image_prod,image_neg,image_letters,image_plus,image_minus,expression]
  grind
#print axioms image_raw
end StarWords.SlotList
