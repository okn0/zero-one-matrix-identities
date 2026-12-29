import TraceExtraction

/-! Two distinguished extra slots represent the infinitesimal
parameter. Each ordinary matrix uses its own pair of exterior slots. -/
namespace StarWords
open Lean.Grind MatrixWords.AL
variable {A : Type} {m n : Nat}

namespace Op
def int (a : Int) : Op A := ⟨fun f l => a * f l, fun _ _ _ => Int.mul_add ..⟩
@[simp] theorem int_act (a : Int) (f : Form A) (l : List A) :
    (int a) f l = a * f l := rfl
@[simp] theorem int_zero : (int 0 : Op A) = 0 := by
  apply ext; intro f l; exact Int.zero_mul _
@[simp] theorem int_one : (int 1 : Op A) = 1 := by
  apply ext;intro f l;exact Int.one_mul _
theorem int_add (a b : Int) : (int (a+b) : Op A) = int a + int b := by
  apply ext;intro f l;exact Int.add_mul _ _ _
theorem int_neg (a : Int) : (int (-a) : Op A) = -int a := by
  apply ext;intro f l;exact Int.neg_mul _ _

theorem int_prop {P : Op A → Prop} (h0 : P 0) (h1 : P 1) (hadd : ∀ {x y}, P x → P y → P (x+y))
    (hneg : ∀ {x}, P x → P (-x)) (c : Int) : P (int c) := by
  have t (j : Nat) : P (int (j:Int)) := by
    induction j with
    | zero => rw [show ((0:Nat):Int)=0 by rfl,int_zero]; exact h0
    | succ j ih =>
      rw [show ((j+1:Nat):Int) = (j:Int)+1 by omega,int_add,int_one]
      exact hadd ih h1
  cases c with
  | ofNat j => exact t j
  | negSucc j =>
    rw [show Int.negSucc j= -((j+1:Nat):Int) by omega,int_neg]
    exact hneg (t _)

theorem int_grade (c : Int) : Grade false (int c : Op A) := int_prop .zero .one .add .neg c
theorem int_cost (E : Frame m A) (c : Int) : Cost E 0 (int c) := int_prop .zero .unit .add .neg c

def basis [DecidableEq A] (a : A) := gen (fun b => if a=b then 1 else 0)

theorem basis_odd [DecidableEq A] (a : A) : Grade true (basis a) := .atom _
theorem basis_order [DecidableEq A] (w : A → Nat) (a : A) : Order w (w a) (basis a) := by
  apply Order.atom;intro i hi
  exact if_neg (fun e => by subst i; omega)

theorem basis_head [DecidableEq A] {a : A} {l : List A}
    (absent : a ∉ l) (f : Form A) : basis a f (a::l) = f l := by
  simp only [basis,gen,pick,if_true,Int.one_mul]
  rw [pick_vanish _ _ (fun i s pe => by
    have ne : a≠i := fun e => absent (pe.mem_iff.mpr (by simp [e]))
    rw [if_neg ne,Int.zero_mul]),Int.sub_zero]

end Op

abbrev Slots (m : Nat) := Option (Option (Bool × Fin m))
abbrev CO (m : Nat) := Op (Slots m)

namespace Slots
def plain (b : Bool) (j : Fin m) : Slots m := some (some (b,j))
def letter (b : Bool) (j : Fin m) := Op.basis (plain b j)
def live : Slots m → Nat
 | some (some _) => 1
 | _ => 0

def aux (m : Nat) : CO m := Op.basis none * Op.basis (some none)
def row (b : Bool) (m : Nat) := (List.finRange m).map (plain b)
def order (m : Nat) := row false m ++ row true m
def whole (m : Nat) : List (Slots m) := none :: some none :: order m

theorem len_order (m : Nat) : (order m).length=2*m := by
  simp [order,row,Nat.two_mul]

theorem charge_whole (m : Nat) : charge live (whole m)=2*m := by
  have e (b : Bool) : charge live (row b m)=m := by
    have z (l : List (Fin m)) : charge live (l.map (plain b))=l.length := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        unfold charge at *
        simp only [List.map_cons, List.sum_cons,ih,List.length_cons,plain,live]
        omega
    rw [row,z,List.length_finRange]
  have r0 := e false
  have r1 := e true
  unfold charge at *
  simp only [whole,List.map_cons,List.sum_cons,order,List.map_append,List.sum_append,r0,r1,live]
  omega

theorem aux_even (m : Nat) : Grade false (aux m) :=
  (Op.basis_odd _).mul (Op.basis_odd _)
theorem aux_order (m : Nat) : Order live 0 (aux m) :=
  (Op.basis_order live (none:Slots m)).mul (Op.basis_order live (some none))
theorem aux_zero (m : Nat) : aux m * aux m=0 := by
  let a : CO m := Op.basis none
  let b : CO m := Op.basis (some none)
  have eq : b*a = -(a*b) := (Op.basis_odd _).odd (Op.basis_odd _)
  have z : a*a=0 := (Op.basis_odd _).square
  change a*b*(a*b)=0
  rw [← Semiring.mul_assoc,Semiring.mul_assoc a b a,eq,Ring.mul_neg,← Semiring.mul_assoc,z]
  grind

theorem aux_read (M : Box n (Slots m)) :
    read (whole m) (Sq.scalar (aux m)*M) = read (order m) M := by
  have a : (none:Slots m) ∉ some none :: order m := by simp [order,row,plain]
  have b : (some none:Slots m) ∉ order m := by simp [order,row,plain]
  apply Sq.ext
  intro i j
  change Op.coeff _ ((Sq.scalar (n:=n) (aux m)*M) i j) = Op.coeff _ (M i j)
  rw [Sq.scalar_mul,aux,Op.coeff,Op.mul_act,Op.mul_act,whole,Op.basis_head a,Op.basis_head b]
  rfl

def first (m : Nat) : Frame m (Slots m) where
  w := live
  p := aux m
  x := letter false
  y := letter true
  gp := aux_even m
  gx _ := Op.basis_odd _
  gy _ := Op.basis_odd _
  cp := aux_order m
  cx i := Op.basis_order live (plain false i)
  cy i := Op.basis_order live (plain true i)

def changed (m : Nat) : Frame m (Slots m) where
  w := live
  p := aux m
  x := letter false
  y i := letter true i + aux m * letter false i
  gp := aux_even m
  gx _ := Op.basis_odd _
  gy i := ((first m).gy i).add ((aux_even m).mul ((first m).gx i))
  cp := aux_order m
  cx i := Op.basis_order live (plain false i)
  cy i := ((first m).cy i).add ((aux_order m).mul ((first m).cx i))

end Slots
end StarWords
