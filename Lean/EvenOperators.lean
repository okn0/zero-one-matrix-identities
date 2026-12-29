import ArmRecursion

/-! The even subring of the exterior operators. A single star arm
supplies four quadratic elements and its top product. -/
namespace StarWords
open Lean.Grind

structure Even (A : Type) where
  val : Op A
  grade : Grade false val

namespace Even
variable {A : Type}
theorem ext {a b : Even A} (h : a.val=b.val) : a=b := by
  cases a;cases b;congr
section
local instance : OfNat (Even A) 0 := ⟨⟨0,.zero⟩⟩
local instance : OfNat (Even A) 1 := ⟨⟨1,.one⟩⟩
local instance : Add (Even A) := ⟨fun a b => ⟨a.val+b.val,a.grade.add b.grade⟩⟩
local instance : Neg (Even A) := ⟨fun a => ⟨-a.val,a.grade.neg⟩⟩
local instance : Mul (Even A) := ⟨fun a b => ⟨a.val*b.val,a.grade.mul b.grade⟩⟩

private theorem laws : Build.Laws (Even A) where
  az a := ext (Semiring.add_zero a.val)
  ac a b := ext (Semiring.add_comm a.val b.val)
  aa a b c := ext (Semiring.add_assoc a.val b.val c.val)
  na a := ext (Ring.neg_add_cancel a.val)
  ma a b c := ext (Semiring.mul_assoc a.val b.val c.val)
  mo a := ext (Semiring.mul_one a.val)
  om a := ext (Semiring.one_mul a.val)
  ml a b c := ext (Semiring.left_distrib a.val b.val c.val)
  mr a b c := ext (Semiring.right_distrib a.val b.val c.val)
  zm a := ext (Semiring.zero_mul a.val)
  mz a := ext (Semiring.mul_zero a.val)

instance : CommRing (Even A) where
  toRing := Build.ring laws
  mul_comm a b := ext (a.grade.even b.grade)
end

@[simp] theorem val_zero : (0 : Even A).val=0 := rfl
@[simp] theorem val_one : (1 : Even A).val=1 := rfl
@[simp] theorem val_add (x y : Even A) : (x+y).val=x.val+y.val := rfl
@[simp] theorem val_neg (x : Even A) : (-x).val= -x.val := rfl
@[simp] theorem val_sub (x y : Even A) : (x-y).val=x.val-y.val := rfl
@[simp] theorem val_mul (x y : Even A) : (x*y).val=x.val*y.val := rfl
theorem val_sum {B : Type} (l : List B) (f : B → Even A) :
    (sum f l).val=sum (fun i => (f i).val) l := sum_apply l f val rfl val_add

attribute [local instance] Semiring.natCast
theorem val_nat (n : Nat) : ((n:Even A)).val = Op.int n := by
  induction n with
  | zero => rw [Semiring.natCast_zero, val_zero];exact Op.int_zero.symm
  | succ n ih => rw [Semiring.natCast_succ,val_add,val_one,ih,Int.natCast_add,Op.int_add,Int.natCast_one,Op.int_one]

def read (l : List A) (z : Even A) := Op.coeff l z.val
theorem read_add (l : List A) (x y : Even A) : read l (x+y) = read l x + read l y := rfl
theorem read_sub (l : List A) (x y : Even A) : read l (x-y) = read l x - read l y := rfl
theorem read_nat (l : List A) (x : Even A) (k : Nat) :
    read l (k*x) = k*read l x := by rw [read,val_mul,val_nat];rfl
theorem read_two (l : List A) (x : Even A) : read l (2*x) = 2*read l x := by
  rw [Semiring.ofNat_eq_natCast 2,read_nat];rfl
theorem read_K (l : List A) (x : Even A) (k : Nat) :
    read l (Seed.K k*x) = ((k:Int)+1)*(k+2)*read l x := by
  rw [Seed.K,← Semiring.natCast_succ,Semiring.ofNat_eq_natCast 2,← Semiring.natCast_add,
    Semiring.mul_assoc,read_nat,read_nat,Int.natCast_add,Int.natCast_add]
  exact (Int.mul_assoc ..).symm

def wt (w : A → Nat) (k : Nat) (x : Even A) := Order w k x.val
namespace wt
variable {w : A → Nat} {x y : Even A} {a b : Nat}
theorem zero : wt w a 0 := Order.zero
theorem one : wt w 0 1 := Order.one
theorem add (u : wt w a x) (v : wt w a y) : wt w a (x+y) := Order.add u v
theorem sub (u : wt w a x) (v : wt w a y) : wt w a (x-y) := by
  rw [Ring.sub_eq_add_neg];exact Order.add u (Order.neg v)
theorem mul (u : wt w a x) (v : wt w b y) : wt w (a+b) (x*y) := Order.mul u v
theorem inc (u : wt w a x) (h : a≤b) : wt w b x := Order.inc u h
theorem nat (k : Nat) : wt w 0 (k:Even A) := by
  induction k with
  | zero => rw [Semiring.natCast_zero]; exact zero
  | succ k ih => rw [Semiring.natCast_succ];exact ih.add one
theorem num (k : Nat) : wt w 0 (OfNat.ofNat k : Even A) := by
  rw [Semiring.ofNat_eq_natCast (α:=Even A) k]; exact nat k
theorem pow (u : wt w 0 x) (k : Nat) : wt w 0 (x^k) := by
  induction k with
  | zero => rw [Semiring.pow_zero];exact one
  | succ k ih => rw [Semiring.pow_succ];exact ih.mul u
end wt
end Even

structure Branch (A : Type) where
  u : Op A
  v : Op A
  s : Op A
  t : Op A
  gu : Grade true u
  gv : Grade true v
  gs : Grade true s
  gt : Grade true t

namespace Branch
variable {A : Type} {a b c d : Op A}
theorem first_zero (ha : Grade true a) (hb : Grade true b) (c : Op A) :
    a*b*(a*c)=0 := by
  rw [← Semiring.mul_assoc,Semiring.mul_assoc a b, hb.odd ha,Ring.mul_neg,
    ← Semiring.mul_assoc,ha.square];grind
theorem last_zero (hb : Grade true b) (hc : Grade true c) (a : Op A) :
    a*b*(c*b)=0 := by
  rw [hc.odd hb, Ring.mul_neg,← Semiring.mul_assoc,Semiring.mul_assoc a b,hb.square]
  grind
theorem cross (hb : Grade true b) (hc : Grade true c) (hd : Grade true d) (a : Op A) :
    a*b*(c*d)= -(a*d*(c*b)) := by
  rw [Semiring.mul_assoc a b,show b*(c*d)=(c*d)*b from ((hc.mul hd).even hb).symm,
    hc.odd hd]
  grind

def arm (p : Branch A) : Arm (Even A) where
  u := ⟨p.u*p.v,p.gu.mul p.gv⟩
  v := ⟨p.u*p.t,p.gu.mul p.gt⟩
  s := ⟨p.s*p.v,p.gs.mul p.gv⟩
  t := ⟨p.s*p.t,p.gs.mul p.gt⟩
  uu := Even.ext (first_zero p.gu p.gv p.v)
  uv := Even.ext (first_zero p.gu p.gv p.t)
  us := Even.ext (last_zero p.gv p.gs p.u)
  vv := Even.ext (first_zero p.gu p.gt p.t)
  vs := Even.ext (cross p.gt p.gs p.gv p.u)
  vt := Even.ext (last_zero p.gt p.gs p.u)
  ss := Even.ext (first_zero p.gs p.gv p.v)
  st := Even.ext (first_zero p.gs p.gv p.t)
  tt := Even.ext (first_zero p.gs p.gt p.t)

end Branch
#print axioms Branch.arm
end StarWords
