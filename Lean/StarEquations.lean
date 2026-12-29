import StarFactorial

/-! Evaluation of the resolvent on the star. First row and leaf
equations for the product with an arbitrary matrix. -/
namespace StarWords
open Lean.Grind
variable {r : Nat} {R A : Type} [Ring R]

theorem sum_succ (f : Fin (r+1) → R) :
    sum f (List.finRange (r+1)) = f 0 + sum (fun i => f i.succ) (List.finRange r) := by
  rw [List.finRange_succ,sum_cons,sum_map]

def fan (U V : Fin r → R) : Sq (r+1) R :=
  ⟨Fin.cases (Fin.cases 0 U) (fun i => Fin.cases (V i) (fun _ => 0))⟩

namespace fan
variable (U V : Fin r → R) (G : Sq (r+1) R)
@[simp] theorem zz : fan U V 0 0 = 0 := rfl
@[simp] theorem upper (i : Fin r) : fan U V 0 i.succ = U i := by simp [fan]
@[simp] theorem lower (i : Fin r) : fan U V i.succ 0 = V i := by simp [fan]
@[simp] theorem leaves (i j : Fin r) : fan U V i.succ j.succ = 0 := by simp [fan]

def dot (U V : Fin r → R) := sum (fun i => U i * V i) (List.finRange r)

def wire (U : Fin r → R) (G : Sq (r+1) R) (j : Fin (r+1)) :=
  dot U (fun i => G i.succ j)

theorem root (j : Fin (r+1)) : (fan U V * G) 0 j = wire U G j := by
  rw [Sq.at_mul,sum_succ]
  simp [wire,dot,Semiring.zero_mul];grind

theorem leaf (i : Fin r) (j : Fin (r+1)) :
    (fan U V * G) i.succ j = V i * G 0 j := by
  rw [Sq.at_mul,fin_single 0,lower]
  intro k h
  cases k using Fin.cases with
  | zero => contradiction
  | succ k => rw [leaves,Semiring.zero_mul]

theorem wire_id0 : wire U 1 0 = 0 := by
  apply sum_zero;intro i _
  simp [Fin.succ_ne_zero,Semiring.mul_zero]
theorem wire_id (j : Fin r) : wire U 1 j.succ = U j := by
  unfold wire dot
  rw [fin_single j]
  · simp [Semiring.mul_one]
  · intro i h; simp [h,Semiring.mul_zero]

end fan

namespace Branch
open fan
variable (p : Fin r → Branch A)
def x := fan (fun i => (p i).u) (fun i => (p i).v)
def y := fan (fun i => (p i).s) (fun i => (p i).t)
def G := resolvent (x p) (y p)

theorem xg : Hom true (x p) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [x,zz,upper,leaves]
  · exact .zero
  · exact (p _).gu
  · exact (p _).gv
  · exact .zero
theorem yg : Hom true (y p) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [y,zz,upper,leaves]
  · exact .zero
  · exact (p _).gs
  · exact (p _).gt
  · exact .zero

theorem G_eq : G p = 1 + x p * G p + y p * (y p * G p) := by
  have h : (1-x p-y p*y p)*G p=1 := (xg p).both_left (yg p)
  rw [← h];grind

def eu := wire (fun i => (p i).u) (1 : Box (r+1) A)
def es := wire (fun i => (p i).s) (1 : Box (r+1) A)
def Gu := wire (fun i => (p i).u) (G p)
def Gs := wire (fun i => (p i).s) (G p)

theorem bottom (i : Fin r) (j : Fin (r+1)) :
    G p i.succ j = (1:Box (r+1) A) i.succ j + (p i).v * G p 0 j + (p i).t * Gs p j := by
  have q := congrArg (fun H : Box (r+1) A => H i.succ j) (G_eq p)
  simp only [Sq.at_add,x,y,leaf,root] at q
  exact q

theorem wires (U : Fin r → Op A) (j : Fin (r+1)) :
    wire U (G p) j=wire U 1 j + dot U (fun i => (p i).v)*G p 0 j +
      dot U (fun i => (p i).t)*Gs p j := by
  unfold wire dot
  simp only [bottom,Semiring.left_distrib,← Semiring.mul_assoc,sum_add,sum_last]

structure Data (g : Seed (Even A)) : Prop where
  a : dot (fun i => (p i).u) (fun i => (p i).v)=g.a.val
  b : dot (fun i => (p i).u) (fun i => (p i).t)=g.b.val
  c : dot (fun i => (p i).s) (fun i => (p i).v)=g.c.val
  d : dot (fun i => (p i).s) (fun i => (p i).t)=g.d.val

namespace Data
variable {p : Fin r → Branch A} {g : Seed (Even A)} (h : Data p g)
include h
theorem entry (j : Fin (r+1)) :
    G p 0 j=(1:Box (r+1) A) 0 j+Gu p j+g.d.val*G p 0 j := by
  have q := congrArg (fun H : Box (r+1) A => H 0 j) (G_eq p)
  simp only [Sq.at_add,x,y,root] at q
  change G p 0 j=(1:Box (r+1) A) 0 j+Gu p j+
    sum (fun i => (p i).s * (y p * G p) i.succ j) (List.finRange r) at q
  simp only [y,leaf,← Semiring.mul_assoc,sum_last] at q
  rw [← h.d];exact q

theorem first (j : Fin (r+1)) :
    Gu p j=eu p j+g.a.val*G p 0 j+g.b.val*Gs p j := by
  rw [← h.a,← h.b]
  exact wires p _ _
theorem second (j : Fin (r+1)) :
    Gs p j=es p j+g.c.val*G p 0 j+g.d.val*Gs p j := by
  rw [← h.c,← h.d]
  exact wires p _ _
end Data
end Branch
#print axioms Branch.Data.entry
end StarWords
