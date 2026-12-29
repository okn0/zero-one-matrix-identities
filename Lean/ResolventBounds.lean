import ChargedLetters

/-! The low-order filtration for products of odd matrices. -/
namespace StarWords
open Lean.Grind
variable {A B : Type} {n m d k : Nat} {X Y : Box n A} {E : Frame m A}

def Bound (E : Frame m A) (d : Nat) (X : Box n A) := ∀ i j, Cost E d (X i j)

namespace Bound
theorem zero : Bound E d (0:Box n A) := fun _ _ => .zero
theorem scalar {p : Op A} (cp : Cost E d p) : Bound E d (Sq.scalar (n:=n) p) := by
  intro i j; rw [Sq.at_scalar];split
  · exact cp
  · exact .zero
theorem one : Bound E 0 (1:Box n A) := scalar .unit
theorem inc (h : Bound E d X) (le : d ≤ k) : Bound E k X :=
  fun i j => (h i j).inc le
theorem add (h : Bound E d X) (g : Bound E d Y) : Bound E d (X+Y) :=
  fun i j => (h i j).add (g i j)
theorem sub (h : Bound E d X) (g : Bound E d Y) : Bound E d (X-Y) := by
  intro i j;rw [Sq.at_sub];exact (h i j).sub (g i j)
theorem mul (h : Bound E d X) (g : Bound E k Y) : Bound E (d+k) (X*Y) := by
  intro i j
  rw [Sq.at_mul]
  exact Cost.sumC fun a _ => (h i a).mul (g a j)

theorem pow (h : Bound E d X) (t : Nat) : Bound E (d*t) (X^t) := by
  induction t with
  | zero => rw [Nat.mul_zero,Semiring.pow_zero];exact one
  | succ t ih => rw [Nat.mul_succ,Semiring.pow_succ];exact ih.mul h

theorem sumC {F : B → Box n A} {l : List B} (h : ∀ i ∈ l, Bound E d (F i)) :
    Bound E d (sum F l) := sum_closed zero add h

theorem full (h : Bound E d X) : Bound E d X.full :=
  scalar (Cost.sumC fun i _ => h i i)
theorem baseB (h : Bound E 0 Y) : Bound E 0 (base Y) := by
  apply sumC
  intro k _
  exact ((h.mul h).pow k).inc (by simp)
theorem lowerB (h : Bound E 1 X) (g : Bound E 0 Y) :
    Bound E (2*(n-2)) (lower X Y) := by
  apply sumC
  intro k hk
  apply sumC
  intro t ht
  have b := g.mul ((h.mul h).pow (k-t))
  have e := ((h.mul h).pow t).mul (b.full.sub b)
  have := List.mem_range.mp hk
  have := List.mem_range.mp ht
  exact e.inc (by omega)

theorem small (hx : Hom true X) (hy : Hom true Y)
    (h : Bound E 1 X) (g : Bound E 0 Y) :
    Bound E (1+2*(n-2)) (defect X Y) := by
  rw [hx.short hy]
  have z : Bound E 1 (core X Y) := h.mul g.baseB
  exact ((g.baseB.inc (by decide : 0 ≤ 1)).add (g.baseB.mul z)).mul (z.lowerB g.baseB)

theorem small_terms (hx : Hom true X) (hy : Hom true Y)
    (h : Bound E 1 X) (g : Bound E 0 Y) :
    Bound E (1+2*(n-2)) (lowTerm X Y) := by
  have z := h.small hx hy g
  have v := ((g.mul g).mul z).inc (show 0+0+(1+2*(n-2)) ≤ 1+2*(n-2) by omega)
  exact (z.sub (v.add v)).sub (((g.mul z).mul g).inc (by omega))

theorem tagged_low (hx : Hom true X) (hy : Hom true Y)
    (h : Bound E 1 X) (g : Bound E 0 Y) :
    Bound E (1+2*(n-2)) (Y*defect X Y) :=
  (g.mul (h.small hx hy g)).inc (by omega)

theorem stepped (nil : E.p*E.p=0)
    (h : Bound E 1 X) (g : Bound E 0 (stepY X Y (Sq.scalar E.p)))
    (hy : Hom true Y) :
    Bound E 1 (stepX X Y (Sq.scalar E.p)) := by
  let t := Sq.scalar (n:=n) E.p
  let V := stepY X Y t
  have u : Bound E 0 t := scalar (Cost.param _)
  have sq : t*t=0 := Sq.sqzero nil
  have y : t*V=t*Y := cut_shift sq _ _
  have y2 : t*(V*V)=t*(Y*Y) := by
    rw [← Semiring.mul_assoc,y,Semiring.mul_assoc]
    have e : Y*V=Y*Y+t*(Y*X) := by
      unfold V stepY
      rw [Semiring.left_distrib,← Semiring.mul_assoc,← hy.moves E.gp,Semiring.mul_assoc t]
    rw [e,cut_shift sq]
  have y3 : t*(V*V*V)=t*(Y*Y*Y) := by
    rw [← Semiring.mul_assoc,y2,Semiring.mul_assoc]
    have e : Y*Y*V=Y*Y*Y+t*(Y*Y*X) := by
      unfold V stepY
      rw [Semiring.left_distrib,← Semiring.mul_assoc (Y*Y),← (hy.mul hy).moves E.gp,Semiring.mul_assoc t]
    rw [e,cut_shift sq]
  have v : Bound E 0 V := g
  have eq : stepX X Y t = X+(t*(V*V*V)+t*(V*V*V)-(t*V+t*V)) := by
    rw [y3,y,stepX]
    grind
  rw [eq]
  have a := u.mul ((v.mul v).mul v)
  have b := u.mul v
  exact h.add (((a.add a).sub (b.add b)).inc (by decide))
end Bound
end StarWords
