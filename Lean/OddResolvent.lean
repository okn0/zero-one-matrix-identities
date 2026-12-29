import TraceTruncation

/-! Odd resolvents. The geometric expressions need no power series,
no determinant, and no field hypothesis. -/
namespace StarWords
open Lean.Grind
variable {A R : Type} {n : Nat} {X Y : Box n A}

theorem geo_comm [Ring R] (x : R) (d : Nat) :
    geo d (x*x) * x = x * geo d (x*x) := by
  unfold geo
  rw [← sum_last,← sum_lead]
  apply sum_eq
  intro i _
  rw [← power_even,← power_left,Semiring.pow_succ]

def base (Y : Box n A) := geo n (Y*Y)
def core (X Y : Box n A) := X * base Y
def evenPart (X Y : Box n A) := base Y * geo n (core X Y * core X Y)
def oddPart (X Y : Box n A) := base Y * core X Y * geo n (core X Y * core X Y)
def resolvent (X Y : Box n A) := evenPart X Y + oddPart X Y
def reverseG (X Y : Box n A) := evenPart X Y - oddPart X Y
def invG (X Y : Box n A) := 1-X-Y*Y
def traceG (X Y : Box n A) := (evenPart X Y).full
def defect (X Y : Box n A) := resolvent X Y * (traceG X Y-evenPart X Y)
def expression (X Y : Box n A) :=
  let G := resolvent X Y
  G + Y*G*Y*G - Y*G*reverseG X Y*Y

namespace Hom
theorem baseG (hy : Hom true Y) : Hom false (base Y) :=
  Hom.geoG (hy.mul hy) n
theorem coreG (hx : Hom true X) (hy : Hom true Y) : Hom true (core X Y) :=
  hx.mul hy.baseG
theorem epart (hx : Hom true X) (hy : Hom true Y) : Hom false (evenPart X Y) :=
  hy.baseG.mul (((hx.coreG hy).mul (hx.coreG hy)).geoG n)
theorem opart (hx : Hom true X) (hy : Hom true Y) : Hom true (oddPart X Y) :=
  (hy.baseG.mul (hx.coreG hy)).mul (((hx.coreG hy).mul (hx.coreG hy)).geoG n)

theorem base_left (hy : Hom true Y) : (1-Y*Y)*base Y = 1 := by
  rw [base,geo_left,hy.even_zero]; grind
theorem base_right (hy : Hom true Y) : base Y*(1-Y*Y) = 1 := by
  rw [base,geo_right,hy.even_zero]; grind

theorem both_left (hx : Hom true X) (hy : Hom true Y) :
    invG X Y * resolvent X Y = 1 := by
  let Z := core X Y
  let U := geo n (Z*Z)
  have zz : Hom true Z := hx.coreG hy
  have eq : resolvent X Y = base Y * ((1+Z)*U) := by
    change base Y * U + base Y * Z * U = _
    grind
  have m : invG X Y * base Y = 1-Z := by
    rw [invG,show 1-X-Y*Y = (1-Y*Y)-X by grind]
    rw [show ((1-Y*Y)-X)*base Y=(1-Y*Y)*base Y - X*base Y by grind,hy.base_left]
    rfl
  rw [eq,← Semiring.mul_assoc,m,← Semiring.mul_assoc,
    show (1-Z)*(1+Z)=1-Z*Z by grind,geo_left n (Z*Z),zz.even_zero]
  grind

theorem both_right (hx : Hom true X) (hy : Hom true Y) :
    resolvent X Y * invG X Y = 1 := by
  let Z := core X Y
  let U := geo n (Z*Z)
  have zz : Hom true Z := hx.coreG hy
  have eq : resolvent X Y = base Y * (U*(1+Z)) := by
    change base Y * U + base Y * Z * U = _
    have t : Z*U=U*Z := (geo_comm _ _).symm
    rw [Semiring.mul_assoc _ Z,t]
    grind
  have m : invG X Y = (1-Z)*(1-Y*Y) := by
    rw [invG,show (1-Z)*(1-Y*Y)=(1-Y*Y)-Z*(1-Y*Y) by grind]
    change _ = (1-Y*Y)-(X*base Y)*(1-Y*Y)
    rw [Semiring.mul_assoc,hy.base_right];grind
  rw [eq,m,Semiring.mul_assoc,← Semiring.mul_assoc (U*(1+Z)),Semiring.mul_assoc U,
    show (1+Z)*(1-Z)=1-Z*Z by grind,geo_right n (Z*Z),zz.even_zero]
  rw [show (1:Box n A)-0=1 by grind,Semiring.one_mul,hy.base_right]

theorem neg_even (X Y : Box n A) : evenPart (-X) Y = evenPart X Y := by
  simp only [evenPart,core,Ring.neg_mul,Ring.mul_neg]
  have e : ∀ p : Box n A, - -p = p := by intro p; grind
  rw [e]

theorem neg_odd (X Y : Box n A) : oddPart (-X) Y = -oddPart X Y := by
  simp only [oddPart,core,Ring.neg_mul,Ring.mul_neg]
  have e : ∀ p : Box n A, - -p = p := by intro p; grind
  rw [e]

theorem flip (X Y : Box n A) : resolvent (-X) Y = reverseG X Y := by
  rw [resolvent,neg_even,neg_odd,reverseG,Ring.sub_eq_add_neg]

theorem short (hx : Hom true X) (hy : Hom true Y) :
    defect X Y = (base Y + base Y * core X Y) * lower (core X Y) (base Y) := by
  have z := (hx.coreG hy).truncated hy.baseG
  dsimp only at z
  rw [defect, ← z, ← Semiring.mul_assoc]
  unfold resolvent oddPart evenPart traceG
  rw [Semiring.right_distrib (base Y) (base Y * core X Y)]
  rfl

end Hom
end StarWords
