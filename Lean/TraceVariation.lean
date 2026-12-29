import OddVariation

/-! The trace-elimination identity before extraction of a coefficient. -/
namespace StarWords
open Lean.Grind
variable {A : Type} {n : Nat} {X Y : Box n A} {p : Op A}

def mainTerm (X Y : Box n A) :=
  let G := resolvent X Y
  evenPart X Y + Y*G*Y*G - Y*G*reverseG X Y*Y

def lowTerm (X Y : Box n A) :=
  let Q := defect X Y
  Q-(Y*Y*Q+Y*Y*Q)-Y*Q*Y

theorem Hom.inverse_defect (hx : Hom true X) (hy : Hom true Y) :
    X * defect X Y =
      defect X Y-Y*Y*defect X Y-traceG X Y+evenPart X Y := by
  have e : invG X Y * defect X Y = traceG X Y-evenPart X Y := by
    rw [defect,← Semiring.mul_assoc,hx.both_left hy,Semiring.one_mul]
  calc
    _ = defect X Y-Y*Y*defect X Y-invG X Y*defect X Y := by unfold invG; grind
    _ = _ := by rw [e];grind

theorem Hom.variation (hp : Grade false p) (nil : p*p=0) (hx : Hom true X) (hy : Hom true Y) :
    let t := Sq.scalar (n:=n) p
    let X' := stepX X Y t
    let Y' := stepY X Y t
    Y' * defect X' Y' = Y*defect X Y +
      t*(lowTerm X Y+mainTerm X Y-traceG X Y) := by
  let t := Sq.scalar (n:=n) p
  let X' := stepX X Y t
  let Y' := stepY X Y t
  let G := resolvent X Y
  let T := traceG X Y
  let R := evenPart X Y
  let O := oddPart X Y
  let B := T-R
  let J := Y*O+O*Y
  let D := -(Y*G+G*Y)
  have tt : t*t=0 := Sq.sqzero nil
  have q : defect X' Y' = defect X Y + t*(D*B+G*J) := by
    have e : traceG X' Y'-evenPart X' Y'=B+t*J := by
      rw [Hom.changeT hp nil hx hy,Hom.changeR hp nil hx hy]
      change T-(R+t*(-J)) = T-R+t*J
      grind
    have cg : Moves t G := ((hx.epart hy).moves hp).add ((hx.opart hy).moves hp)
    have cy : Moves t Y := hy.moves hp
    have cd : Moves t D := ((cy.mul cg).add (cg.mul cy)).neg
    rw [defect,e,Hom.changeG hp nil hx hy,shift_mul tt cg cd]
    rfl
  have second :
      (X*defect X Y + Y*(D*B+G*J)) = lowTerm X Y+mainTerm X Y-T := by
    have z : Y*T = T*Y := (Hom.central (hx.epart hy).tr hy).symm
    have w : Y*(D*B+G*J) =
        -(Y*Y*defect X Y)-Y*defect X Y*Y+Y*G*Y*G-Y*G*reverseG X Y*Y := by
      change Y*((-(Y*G+G*Y))*(T-R)+G*(Y*O+O*Y)) =
        -(Y*Y*(G*(T-R)))-Y*(G*(T-R))*Y+Y*G*Y*(R+O)-Y*G*(R-O)*Y
      have e : G*Y*(T-R)=G*(T*Y)-G*Y*R := by
        rw [show G*Y*(T-R)=G*(Y*T)-G*Y*R by grind,z]
      rw [show -(Y*G+G*Y)*(T-R)= -(Y*G*(T-R))-G*Y*(T-R) by grind,e]
      grind
    rw [w,hx.inverse_defect hy]
    unfold lowTerm mainTerm
    dsimp only
    change _ = _ + (R+Y*G*Y*G-Y*G*reverseG X Y*Y)-T
    unfold T R G
    grind
  change Y' * defect X' Y' = Y * defect X Y + t * _
  rw [q,show Y'=Y+t*X from rfl,
    shift_mul tt (hy.moves hp) (hx.moves hp),second]

#print axioms Hom.variation
end StarWords
