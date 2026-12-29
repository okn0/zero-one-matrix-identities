import SquareArrays
import PairCancellation

/-!
The exterior generators act by signed removal. A product applied to the
empty-list delta and read on an ordered list extracts its coefficient
in the wedge basis. We prove equalities of operators on all test functions.
-/
namespace StarWords
open Lean.Grind MatrixWords.AL
abbrev Form (A : Type) := List A → Int

structure Op (A : Type) where
  act : Form A → Form A
  plus : ∀ f g l, act (fun w => f w + g w) l = act f l + act g l

namespace Op
variable {A B : Type}
instance : CoeFun (Op A) (fun _ => Form A → Form A) := ⟨act⟩
theorem ext {X Y : Op A} (h : ∀ f l, X f l = Y f l) : X = Y := by
  cases X; cases Y
  simp only [mk.injEq]
  exact funext (fun f => funext (h f))

theorem act_zero (X : Op A) (l : List A) : X (fun _ => 0) l = 0 := by
  have h := X.plus (fun _ => 0) (fun _ => 0) l
  simp only [Int.zero_add] at h
  omega

theorem act_neg (X : Op A) (f : Form A) (l : List A) :
    X (fun s => -f s) l = - X f l := by
  have h := X.plus (fun s => -f s) f l
  simp only [Ring.neg_add_cancel,act_zero] at h
  omega

theorem act_sub (X : Op A) (f g : Form A) (l : List A) :
    X (fun s => f s - g s) l = X f l - X g l := by
  simp only [Int.sub_eq_add_neg,plus,act_neg]

theorem act_total (X : Op A) (s : List B) (f : B → Form A) (l : List A) :
    X (fun w => MatrixWords.total (fun a => f a w) s) l =
      MatrixWords.total (fun a => X (f a) l) s := by
  induction s with
  | nil => exact X.act_zero l
  | cons a s ih => simp only [MatrixWords.total_cons,plus,ih]

section
local instance : OfNat (Op A) 0 := ⟨⟨fun _ _ => 0,fun _ _ _ => rfl⟩⟩
local instance : OfNat (Op A) 1 := ⟨⟨fun f => f,fun _ _ _ => rfl⟩⟩
local instance : Add (Op A) :=
  ⟨fun X Y => ⟨fun f l => X f l + Y f l,by
    intro f g l; rw [X.plus,Y.plus]; omega⟩⟩
local instance : Neg (Op A) :=
  ⟨fun X => ⟨fun f l => -X f l,by
    intro f g l; rw [X.plus]; omega⟩⟩
local instance : Mul (Op A) := ⟨fun X Y => ⟨fun f => X (Y f),by
    intro f g l
    rw [show Y (fun t => f t+g t) = (fun t => Y f t + Y g t) from funext (Y.plus f g),X.plus]⟩⟩

private theorem laws : Build.Laws (Op A) where
  az X := ext fun f l => Int.add_zero (X f l)
  ac X Y := ext fun f l => Int.add_comm (X f l) (Y f l)
  aa X Y Z := ext fun f l => Int.add_assoc (X f l) (Y f l) (Z f l)
  na X := ext fun f l => Ring.neg_add_cancel (X f l)
  ma _ _ _ := rfl
  om _ := rfl
  mo _ := rfl
  ml X Y Z := ext fun f l => X.plus (Y f) (Z f) l
  mr _ _ _ := rfl
  zm _ := rfl
  mz X := ext fun _ l => X.act_zero l

instance : Ring (Op A) := Build.ring laws
end

@[simp] theorem zero_act (f : Form A) (l : List A) : (0 : Op A) f l = 0 := rfl
@[simp] theorem one_act (f : Form A) (l : List A) : (1 : Op A) f l = f l := rfl
@[simp] theorem neg_act (X : Op A) (f : Form A) (l : List A) :
    (-X) f l = -X f l := rfl
@[simp] theorem add_act (X Y : Op A) (f : Form A) (l : List A) :
    (X + Y) f l = X f l + Y f l := rfl
@[simp] theorem sub_act (X Y : Op A) (f : Form A) (l : List A) :
    (X - Y) f l = X f l - Y f l := rfl
theorem mul_act (X Y : Op A) (f : Form A) (l : List A) : (X*Y) f l = X (Y f) l := rfl

theorem sum_act (s : List B) (Z : B → Op A) (f : Form A) (l : List A) :
    sum Z s f l = MatrixWords.total (fun i => Z i f l) s := by
  induction s <;> simp only [sum_nil,sum_cons,zero_act,add_act,MatrixWords.total_nil,
    MatrixWords.total_cons, *]

def gen (a : A → Int) : Op A := ⟨fun f l => pick l (fun j t => a j * f t),by
  intro f g l; simp only [Int.mul_add,pick_add]⟩

theorem gen_neg (a b : A → Int) : gen a * gen b = -(gen b * gen a) := by
  apply ext
  intro f l
  have e := pick_twice l (fun i j t => a i * b j * f t)
  simp only [mul_act,neg_act,gen,← pick_scale,← Int.mul_assoc]
  rw [e]
  congr 1
  apply pick_agree
  intro j r _
  apply pick_agree
  intro i s _
  grind

theorem no_two {X : Op A} (e : X = -X) : X = 0 := by
  apply ext
  intro f l
  have h := congrArg (fun Y : Op A => Y f l) e
  simp only [neg_act] at h
  rw [zero_act]
  omega

def empty : Form A
  | [] => 1
  | _::_ => 0
def coeff (l : List A) (X : Op A) : Int := X empty l
theorem coeff_add (l : List A) (X Y : Op A) :
    coeff l (X+Y) = coeff l X + coeff l Y := rfl
theorem coeff_sub (l : List A) (X Y : Op A) :
    coeff l (X-Y) = coeff l X - coeff l Y := rfl

end Op
end StarWords
