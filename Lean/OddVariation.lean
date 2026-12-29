import OddResolvent

/-! First-order changes via an even square-zero parameter. -/
namespace StarWords
open Lean.Grind
variable {R : Type} [Ring R] {t x y z u v : R}
def Moves (t x : R) := t*x=x*t
theorem Moves.add (hx : Moves t x) (hy : Moves t y) : Moves t (x+y) := by
  unfold Moves at *
  rw [Semiring.left_distrib,hx,hy,Semiring.right_distrib]
theorem Moves.sub (hx : Moves t x) (hy : Moves t y) : Moves t (x-y) := by
  unfold Moves at *
  rw [Ring.sub_eq_add_neg,Semiring.left_distrib,Ring.mul_neg,hx,hy,Semiring.right_distrib,
    Ring.neg_mul]
theorem Moves.neg (hx : Moves t x) : Moves t (-x) := by
  unfold Moves at *
  rw [Ring.mul_neg,hx,Ring.neg_mul]
theorem Moves.mul (hx : Moves t x) (hy : Moves t y) : Moves t (x*y) := by
  unfold Moves at *
  rw [← Semiring.mul_assoc,hx,Semiring.mul_assoc,hy,Semiring.mul_assoc]
theorem Moves.one (t : R) : Moves t 1 := by unfold Moves;grind

theorem shift_mul (nil : t*t=0) (hx : Moves t x) (hu : Moves t u) (y v : R) :
    (x+t*u)*(y+t*v) = x*y + t*(u*y+x*v) := by
  have bit : x*(t*v)=t*(x*v) := by rw [← Semiring.mul_assoc,← hx,Semiring.mul_assoc]
  have gone : (t*u)*(t*v)=0 := by
    rw [Semiring.mul_assoc,← Semiring.mul_assoc u,← hu,Semiring.mul_assoc t u,
        ← Semiring.mul_assoc, nil,Semiring.zero_mul]
  rw [Semiring.right_distrib,Semiring.left_distrib,Semiring.left_distrib (t*u),bit,gone]
  grind

theorem cut_shift (nil : t*t=0) (x y : R) : t*(x+t*y) = t*x := by
  rw [Semiring.left_distrib,← Semiring.mul_assoc,nil,Semiring.zero_mul]
  grind

theorem vary_inverse {h g g' : R} (nil : t*t=0) (hc : Moves t h) (yc : Moves t y)
    (hg : h*g=1)
    (hn : g' * (h+t*(y*h+h*y))=1) : g' = g+t*(-(y*g+g*y)) := by
  have eq : (h+t*(y*h+h*y))*(g+t*(-(y*g+g*y)))=1 := by
    rw [shift_mul nil hc ((yc.mul hc).add (hc.mul yc)),hg]
    have e : (y*h+h*y)*g+h*(-(y*g+g*y))=0 := by
      rw [show (y*h+h*y)*g+h*(-(y*g+g*y))=y*(h*g)-(h*g)*y by grind,hg]
      grind
    rw [e]; grind
  exact calc
    _ = g' * ((h+t*(y*h+h*y))*(g+t*(-(y*g+g*y)))) := by rw [eq,Semiring.mul_one]
    _ = _ := by rw [← Semiring.mul_assoc,hn,Semiring.one_mul]

def stepX (x y t : R) := x+t*((y*y*y+y*y*y)-(y+y))
def stepY (x y t : R) := y+t*x

theorem vary_base (nil : t*t=0) (hc : Moves t x) (yc : Moves t y) :
    1-stepX x y t-stepY x y t*stepY x y t =
    1-x-y*y+t*(y*(1-x-y*y)+(1-x-y*y)*y) := by
  rw [stepX,stepY,shift_mul nil yc hc]
  grind

variable {A : Type} {n : Nat} {X Y : Box n A} {p : Op A}
theorem Hom.moves (hp : Grade false p) {b : Bool} (hx : Hom b X) :
    Moves (Sq.scalar p) X := Hom.central hp hx

theorem Hom.stepXG (hp : Grade false p) (hx : Hom true X) (hy : Hom true Y) :
    Hom true (stepX X Y (Sq.scalar p)) :=
  hx.add ((Hom.scalar hp).mul
    ((((hy.mul hy).mul hy).add ((hy.mul hy).mul hy)).sub (hy.add hy)))

theorem Hom.stepYG (hp : Grade false p) (hx : Hom true X) (hy : Hom true Y) :
    Hom true (stepY X Y (Sq.scalar p)) :=
  hy.add ((Hom.scalar hp).mul hx)

theorem Sq.sqzero (nil : p*p=0) : (Sq.scalar (n:=n) p) * Sq.scalar p = 0 := by
  apply Sq.ext;intro i j
  rw [Sq.scalar_mul,Sq.at_scalar,Sq.at_zero]
  split
  · exact nil
  · exact Semiring.mul_zero _

theorem Hom.changeG (hp : Grade false p) (nil : p*p=0) (hx : Hom true X) (hy : Hom true Y) :
    let t := Sq.scalar (n:=n) p
    resolvent (stepX X Y t) (stepY X Y t) =
      resolvent X Y + t * (-(Y * resolvent X Y + resolvent X Y * Y)) := by
  let t := Sq.scalar (n:=n) p
  have cx := hx.moves hp
  have cy := hy.moves hp
  have G' := (Hom.stepXG hp hx hy).both_right (Hom.stepYG hp hx hy)
  rw [invG,vary_base (Sq.sqzero nil) cx cy] at G'
  exact vary_inverse (Sq.sqzero nil) (((Moves.one t).sub cx).sub (cy.mul cy))
    cy (hx.both_left hy) G'
theorem Hom.changeRev (hp : Grade false p) (nil : p*p=0) (hx : Hom true X) (hy : Hom true Y) :
    let t := Sq.scalar (n:=n) p
    reverseG (stepX X Y t) (stepY X Y t) =
      reverseG X Y + t * (Y * reverseG X Y + reverseG X Y * Y) := by
  let t := Sq.scalar (n:=n) p
  have s : Sq.scalar (-p) = - t := by
    apply Sq.ext; intro i j
    simp only [Sq.at_scalar,Sq.at_neg,t];split <;> grind
  have z : (-p)*(-p)=0 := by rw [Ring.neg_mul,Ring.mul_neg,nil];grind
  have q := Hom.changeG hp.neg z hx.neg hy
  dsimp only at q
  rw [s,show stepX (-X) Y (-t) = -stepX X Y t by unfold stepX; grind,
    show stepY (-X) Y (-t) = stepY X Y t by unfold stepY; grind,
    Hom.flip,Hom.flip] at q
  dsimp only
  rw [q]
  grind

theorem cancel_two {B C : Box n A} (h : B+B=C+C) : B=C := by
  apply Sq.ext;intro i j
  apply Op.ext;intro f l
  have v := congrArg (fun X : Box n A => X i j f l) h
  simp only [Sq.at_add,Op.add_act] at v
  omega

theorem Hom.changeR (hp : Grade false p) (nil : p*p=0) (hx : Hom true X) (hy : Hom true Y) :
    let t := Sq.scalar (n:=n) p
    evenPart (stepX X Y t) (stepY X Y t) =
      evenPart X Y + t * (-(Y * oddPart X Y + oddPart X Y * Y)) := by
  let t := Sq.scalar (n:=n) p
  have q := Hom.changeG hp nil hx hy
  have u := Hom.changeRev hp nil hx hy
  dsimp only [resolvent] at q
  dsimp only [reverseG] at u
  dsimp only
  apply cancel_two
  let V := evenPart (stepX X Y t) (stepY X Y t)
  let W := oddPart (stepX X Y t) (stepY X Y t)
  rw [show V+V = (V+W)+(V-W) by grind,q,u]
  grind

theorem Hom.changeT (hp : Grade false p) (nil : p*p=0) (hx : Hom true X) (hy : Hom true Y) :
    let t := Sq.scalar (n:=n) p
    traceG (stepX X Y t) (stepY X Y t) = traceG X Y := by
  dsimp only
  rw [traceG,traceG,Hom.changeR hp nil hx hy,Sq.full,Sq.full,
    Sq.tr_add,Sq.tr_smul]
  have z : (-(Y*oddPart X Y + oddPart X Y*Y)).tr=0 := by
    rw [show ∀ B : Box n A, (-B).tr = -B.tr by intro B; simp only [Sq.tr,Sq.at_neg,sum_neg],
      Sq.tr_add,hy.tr_odd (hx.opart hy)]
    grind
  rw [z,Semiring.mul_zero,Semiring.add_zero]

#print axioms Hom.changeT
end StarWords
