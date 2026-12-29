import StarEquations

/-! Elimination in the two block equations and the diagonal entries.
All signs are obtained by moving an odd generator across another. -/
namespace StarWords
open Lean.Grind
variable {A : Type} {r : Nat}

namespace Seed
variable {R : Type} [CommRing R] (g : Seed R)
theorem Hinv : g.H*(1-g.d-g.a-g.b*g.z*g.c)=1 := by
  have e := g.pj
  have d := g.zj
  unfold H W;grind

theorem traced : g.H-g.H*(g.a+g.b*g.z*g.c)-g.z*g.d-g.z*g.c*g.H*(g.b+g.b*g.z*g.d)
      = 2 + g.M*g.j := by
  have e := g.pj
  have d := g.zj
  unfold M H W;grind
end Seed

namespace Branch.Data
open fan
variable {p : Fin r → Branch A} {g : Seed (Even A)} (h : Data p g)
include h
theorem solve_s (j : Fin (r+1)) :
    Gs p j = g.z.val * (es p j + g.c.val*G p 0 j) := by
  have hz : g.z.val*(1-g.d.val)=1 := by
    have z : g.z*(1-g.d)=1 := by rw [CommSemiring.mul_comm];exact g.zj
    exact congrArg Even.val z
  have e : (1-g.d.val)*Gs p j = es p j + g.c.val*G p 0 j := by
    rw [show (1-g.d.val)*Gs p j=Gs p j-g.d.val*Gs p j by grind]
    conv => lhs; lhs; rw [h.second j]
    grind
  rw [← e,← Semiring.mul_assoc,hz,Semiring.one_mul]

theorem solve (j : Fin (r+1)) :
    G p 0 j = g.H.val * ((1:Box (r+1) A) 0 j + eu p j + g.b.val*g.z.val*es p j) := by
  have hz : g.H.val*(1-g.d.val-g.a.val-g.b.val*g.z.val*g.c.val)=1 :=
    congrArg Even.val g.Hinv
  have e := h.entry j
  rw [h.first,h.solve_s] at e
  have eq : (1-g.d.val-g.a.val-g.b.val*g.z.val*g.c.val)*G p 0 j =
      (1:Box (r+1) A) 0 j + eu p j + g.b.val*g.z.val*es p j := by
    calc
      _ = G p 0 j - (g.a.val*G p 0 j + g.b.val*(g.z.val*(g.c.val*G p 0 j)) +
          g.d.val*G p 0 j) := by grind
      _ = _ := by
        conv => lhs; lhs; rw [e]
        grind
  rw [← eq,← Semiring.mul_assoc,hz,Semiring.one_mul]

theorem center : G p 0 0 = g.H.val := by
  rw [h.solve,eu,es,wire_id0,wire_id0,Sq.at_one,if_pos rfl];grind

theorem edge (i : Fin r) :
    G p 0 i.succ = g.H.val * ((p i).u + g.b.val*g.z.val*(p i).s) := by
  rw [h.solve,eu,es,wire_id,wire_id,Sq.at_one,if_neg (Ne.symm (Fin.succ_ne_zero i))]
  grind

theorem turn (i : Fin r) {b : Op A} (hb : Grade true b) :
    b * G p 0 i.succ = -(g.H.val * ((p i).u*b + g.b.val*g.z.val*((p i).s*b))) := by
  have e : Grade true ((p i).u + g.b.val*g.z.val*(p i).s) :=
    (p i).gu.add ((g.b.grade.mul g.z.grade).mul (p i).gs)
  rw [h.edge,← Semiring.mul_assoc,← g.H.grade.even hb,Semiring.mul_assoc,hb.odd e]
  grind

theorem diagonal (i : Fin r) :
    G p i.succ i.succ = 1 -
      g.H.val*((p i).u*(p i).v+g.b.val*g.z.val*((p i).s*(p i).v)) -
      g.z.val*((p i).s*(p i).t) -
      g.z.val*g.c.val*g.H.val*((p i).u*(p i).t+g.b.val*g.z.val*((p i).s*(p i).t)) := by
  rw [bottom,h.solve_s,es,wire_id,Sq.at_one,if_pos rfl,h.turn i (p i).gv,
    ← Semiring.mul_assoc (p i).t,← g.z.grade.even (p i).gt,Semiring.mul_assoc g.z.val,
    Semiring.left_distrib (p i).t,(p i).gt.odd (p i).gs,← Semiring.mul_assoc (p i).t,
    ← g.c.grade.even (p i).gt,Semiring.mul_assoc g.c.val,h.turn i (p i).gt]
  grind

omit h in
theorem ones {B : Type} (l : List B) :
    sum (fun _ => (1:Op A)) l = Op.int l.length := by
  induction l with
  | nil => exact Op.int_zero.symm
  | cons i l ih =>
    rw [sum_cons,ih,List.length_cons,Int.natCast_succ,Op.int_add,Op.int_one,
        Semiring.add_comm]

theorem trace : (G p).tr = Op.int ((r:Int)+2) + (g.M*g.j).val := by
  rw [Sq.tr,sum_succ,h.center]
  simp only [h.diagonal,sum_sub,sum_add,sum_lead,ones,List.length_finRange]
  have a := h.a
  have b := h.b
  have c := h.c
  have d := h.d
  unfold dot at a b c d
  rw [a,b,c,d]
  have eq := congrArg Even.val g.traced
  have z : ((2:Even A)).val = Op.int 2 := by
    rw [Semiring.ofNat_eq_natCast 2,Even.val_nat];rfl
  simp only [Even.val_sub,Even.val_mul,Even.val_add,z] at eq
  rw [Op.int_add,Even.val_mul,Semiring.add_assoc (Op.int r),← eq]
  grind

end Branch.Data
#print axioms Branch.Data.trace
end StarWords
