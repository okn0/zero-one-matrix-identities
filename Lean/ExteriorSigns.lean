import ExteriorOperators

/-! Even/odd signs, including the trace of a product of two odd matrices. -/
namespace StarWords
open Lean.Grind
variable {A : Type} {n : Nat} {a b : Bool} {p q : Op A}

inductive Grade : Bool → Op A → Prop where
 | atom (p : A → Int) : Grade true (Op.gen p)
 | zero {b : Bool} : Grade b 0
 | one : Grade false 1
 | add {a : Bool} {p q : Op A} : Grade a p → Grade a q → Grade a (p+q)
 | neg {a : Bool} {p : Op A} : Grade a p → Grade a (-p)
 | mul {a b : Bool} {p q : Op A} : Grade a p → Grade b q → Grade (a ^^ b) (p*q)

namespace Grade

theorem sub (hp : Grade a p) (hq : Grade a q) : Grade a (p-q) := by
  rw [Ring.sub_eq_add_neg]; exact hp.add hq.neg

theorem sumG {B : Type} {s : List B} {F : B → Op A}
    (h : ∀ i ∈ s, Grade a (F i)) : Grade a (sum F s) :=
  sum_closed .zero .add h

theorem atomic (hp : Grade a p) (j : A → Int) :
    p * Op.gen j = if a then -(Op.gen j * p) else Op.gen j * p := by
  induction hp with
  | atom z => exact Op.gen_neg z j
  | zero => simp [Semiring.zero_mul,Semiring.mul_zero]; grind
  | one => simp [Semiring.one_mul,Semiring.mul_one]
  | @add a u v _ _ hu hv =>
    rw [Semiring.right_distrib,hu,hv]; cases a <;> simp <;> grind
  | @neg a u _ hu =>
    rw [Ring.neg_mul,hu]; cases a <;> simp <;> grind
  | @mul a b u v _ _ hu hv =>
    rw [Semiring.mul_assoc,hv]
    cases b <;> simp only [↓reduceIte,Bool.false_eq_true,Ring.mul_neg,← Semiring.mul_assoc,hu]
    all_goals cases a <;> simp <;> grind

theorem commute (hp : Grade a p) (hq : Grade b q) :
    p*q = if a && b then -(q*p) else q*p := by
  induction hq with
  | atom z => simpa using hp.atomic z
  | zero => simp [Semiring.zero_mul,Semiring.mul_zero]; grind
  | one => simp [Semiring.one_mul,Semiring.mul_one]
  | @add b u v _ _ hu hv =>
    rw [Semiring.left_distrib,hu,hv]; split <;> grind
  | @neg b u _ hu =>
    rw [Ring.mul_neg,hu]; split <;> grind
  | @mul b c u v _ _ hu hv =>
    rw [← Semiring.mul_assoc,hu]
    split <;> simp only [Ring.neg_mul,Semiring.mul_assoc,hv]
    all_goals cases a <;> cases b <;> cases c <;> simp_all <;> grind

theorem odd (hp : Grade true p) (hq : Grade true q) : p*q = -(q*p) := hp.commute hq
theorem even (hp : Grade false p) (hq : Grade b q) : p*q = q*p := hp.commute hq
theorem square (hp : Grade true p) : p*p = 0 := Op.no_two (hp.odd hp)
end Grade

abbrev Box (n : Nat) (A : Type) := Sq n (Op A)
def Hom (b : Bool) (M : Box n A) := ∀ i j, Grade b (M i j)

namespace Hom
variable {X Y : Box n A}

theorem zero : Hom a (0 : Box n A) := fun _ _ => .zero
theorem one : Hom false (1 : Box n A) := by
  intro i j; rw [Sq.at_one]; split
  · exact .one
  · exact .zero
theorem scalar (g : Grade a p) : Hom a (Sq.scalar (n:=n) p) := by
  intro i j; rw [Sq.at_scalar]; split
  · exact g
  · exact .zero
theorem neg (h : Hom a X) : Hom a (-X) := fun i j => (h i j).neg
theorem add (h : Hom a X) (k : Hom a Y) : Hom a (X+Y) :=
  fun i j => (h i j).add (k i j)
theorem sub (h : Hom a X) (k : Hom a Y) : Hom a (X-Y) := by
  rw [Ring.sub_eq_add_neg]; exact h.add k.neg

theorem mul (h : Hom a X) (k : Hom b Y) : Hom (a ^^ b) (X*Y) := by
  intro i j; rw [Sq.at_mul]
  exact Grade.sumG fun l _ => (h i l).mul (k l j)

theorem sumG {B : Type} {s : List B} {F : B → Box n A}
    (h : ∀ i ∈ s, Hom a (F i)) : Hom a (sum F s) := sum_closed zero add h

theorem tr (h : Hom a X) : Grade a X.tr := Grade.sumG fun i _ => h i i
theorem full (h : Hom a X) : Hom a X.full := scalar h.tr

theorem even_pow (h : Hom false X) (k : Nat) : Hom false (X^k) := by
  induction k with
  | zero => rw [Semiring.pow_zero]; exact one
  | succ k ih => rw [Semiring.pow_succ]; exact ih.mul h

theorem tr_odd (h : Hom true X) (k : Hom true Y) : (X*Y).tr = -(Y*X).tr := by
  simp only [Sq.tr,Sq.at_mul]
  rw [sum_sum,← sum_neg]
  apply sum_eq
  intro i _
  rw [← sum_neg]
  exact sum_eq fun j _ => (h j i).odd (k i j)

theorem central (hp : Grade false p) (k : Hom b X) :
    Sq.scalar p * X = X * Sq.scalar p := by
  apply Sq.ext; intro i j
  rw [Sq.scalar_mul,Sq.mul_scalar,hp.even (k i j)]

end Hom
end StarWords
