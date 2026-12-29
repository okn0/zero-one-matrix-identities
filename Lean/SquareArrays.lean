import OrderedRingSums

/-! Square arrays over a possibly noncommutative ring. -/
namespace StarWords
open Lean.Grind

structure Sq (n : Nat) (R : Type) where
  at' : Fin n → Fin n → R

namespace Sq
variable {n : Nat} {R : Type} [Ring R]
instance : CoeFun (Sq n R) (fun _ => Fin n → Fin n → R) := ⟨at'⟩

omit [Ring R] in
theorem ext {X Y : Sq n R} (h : ∀ i j, X i j = Y i j) : X = Y := by
  cases X; cases Y
  exact congrArg Sq.mk (funext fun i => funext (h i))

def scalar (z : R) : Sq n R := ⟨fun i j => if i=j then z else 0⟩

section
local instance : OfNat (Sq n R) 0 := ⟨⟨fun _ _ => 0⟩⟩
local instance : OfNat (Sq n R) 1 := ⟨scalar 1⟩
local instance : Add (Sq n R) := ⟨fun X Y => ⟨fun i j => X i j + Y i j⟩⟩
local instance : Neg (Sq n R) := ⟨fun X => ⟨fun i j => -X i j⟩⟩
local instance : Mul (Sq n R) :=
  ⟨fun X Y => ⟨fun i j => sum (fun k => X i k * Y k j) (List.finRange n)⟩⟩

private theorem laws : Build.Laws (Sq n R) where
  az X := ext fun i j => Semiring.add_zero (X i j)
  ac X Y := ext fun i j => Semiring.add_comm (X i j) (Y i j)
  aa X Y Z := ext fun i j => Semiring.add_assoc (X i j) (Y i j) (Z i j)
  na X := ext fun i j => Ring.neg_add_cancel (X i j)
  ma X Y Z := by
    apply ext
    intro i j
    change sum (fun k => sum (fun l => X i l * Y l k) (List.finRange n) * Z k j) _ =
      sum (fun l => X i l * sum (fun k => Y l k * Z k j) (List.finRange n)) _
    simp only [← sum_last,← sum_lead,Semiring.mul_assoc]
    rw [sum_sum]
  mo X := by
    apply ext
    intro i j
    change sum (fun k => X i k * (if k=j then 1 else 0)) _ = X i j
    rw [fin_single j]
    · simp [Semiring.mul_one]
    · intro t e; simp [e,Semiring.mul_zero]
  om X := by
    apply ext
    intro i j
    change sum (fun k => (if i=k then 1 else 0) * X k j) _ = X i j
    rw [fin_single i]
    · simp [Semiring.one_mul]
    · intro t e; simp [Ne.symm e,Semiring.zero_mul]
  ml X Y Z := by
    apply ext
    intro i j
    change sum (fun k => X i k * (Y k j + Z k j)) _ =
      sum (fun k => X i k * Y k j) _ + sum (fun k => X i k * Z k j) _
    simp only [Semiring.left_distrib,sum_add]
  mr X Y Z := by
    apply ext
    intro i j
    change sum (fun k => (X i k + Y i k) * Z k j) _ =
      sum (fun k => X i k * Z k j) _ + sum (fun k => Y i k * Z k j) _
    simp only [Semiring.right_distrib,sum_add]
  zm X := by
    apply ext
    intro i j
    exact sum_zero (f:=fun k => 0 * X k j) (fun _ _ => Semiring.zero_mul _)
  mz X := by
    apply ext
    intro i j
    exact sum_zero (f:=fun k => X i k * 0) (fun _ _ => Semiring.mul_zero _)

instance : Ring (Sq n R) := Build.ring laws
end

@[simp] theorem at_zero (i j : Fin n) : (0:Sq n R) i j = 0 := rfl
@[simp] theorem at_one (i j : Fin n) : (1:Sq n R) i j = if i=j then 1 else 0 := rfl
@[simp] theorem at_neg (X : Sq n R) (i j : Fin n) : (-X) i j = -X i j := rfl
@[simp] theorem at_add (X Y : Sq n R) (i j : Fin n) : (X+Y) i j = X i j + Y i j := rfl
@[simp] theorem at_sub (X Y : Sq n R) (i j : Fin n) : (X-Y) i j = X i j - Y i j :=
  (Ring.sub_eq_add_neg _ _).symm
theorem at_mul (X Y : Sq n R) (i j : Fin n) :
    (X*Y) i j = sum (fun k => X i k * Y k j) (List.finRange n) := rfl
@[simp] theorem at_scalar (z : R) (i j : Fin n) :
    (scalar z : Sq n R) i j = if i=j then z else 0 := rfl

theorem at_sum {A : Type} (l : List A) (f : A → Sq n R) (i j : Fin n) :
    sum f l i j = sum (fun a => f a i j) l := sum_apply l f (fun X => X i j) rfl (fun _ _ => rfl)

@[simp] theorem mul_scalar (X : Sq n R) (z : R) (i j : Fin n) :
    (X * scalar (n:=n) z) i j = X i j * z := by
  rw [at_mul,fin_single j]
  · simp
  · intro t e; simp [e,Semiring.mul_zero]
@[simp] theorem scalar_mul (X : Sq n R) (z : R) (i j : Fin n) :
    (scalar (n:=n) z * X) i j = z * X i j := by
  rw [at_mul,fin_single i]
  · simp
  · intro t e; simp [Ne.symm e,Semiring.zero_mul]

def tr (X : Sq n R) := sum (fun i => X i i) (List.finRange n)
def full (X : Sq n R) := scalar (n:=n) (tr X)

theorem tr_add (X Y : Sq n R) : tr (X+Y) = tr X + tr Y := sum_add _ _ _
theorem tr_sub (X Y : Sq n R) : tr (X-Y) = tr X - tr Y := by
  simp only [tr,at_sub,sum_sub]
theorem scalar_add (a b : R) : (scalar (n:=n) (a+b)) = scalar a + scalar b := by
  apply ext; intro i j; simp only [at_scalar,at_add]; split <;> grind
theorem scalar_sub (a b : R) : (scalar (n:=n) (a-b)) = scalar a - scalar b := by
  apply ext; intro i j; simp only [at_scalar,at_sub]; split <;> grind

theorem tr_sum {A : Type} (l : List A) (f : A → Sq n R) :
    tr (sum f l) = sum (fun i => tr (f i)) l := by
  apply sum_apply _ _ tr _ tr_add
  exact sum_zero (fun _ _ => rfl)

theorem tr_smul (t : R) (X : Sq n R) :
    tr (scalar t * X) = t * tr X := by
  simp only [tr,scalar_mul,sum_lead]

end Sq
end StarWords
