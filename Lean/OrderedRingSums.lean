import MatrixProducts

/-! Ring operations with no commutativity assumption.
Only the Lean distribution is used. -/
namespace StarWords
open Lean.Grind
namespace Build
variable {R : Type} [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1]

def times (x : R) : Nat → R
  | 0 => 0
  | k+1 => times x k + x

def mult (x : R) : Int → R
  | .ofNat n => times x n
  | .negSucc n => - times x (n+1)

def power (x : R) : Nat → R
  | 0 => 1
  | k+1 => power x k * x

structure Laws (R : Type) [Add R] [Mul R] [Neg R] [OfNat R 0] [OfNat R 1] : Prop where
  az : ∀ a : R, a + 0 = a
  ac : ∀ a b : R, a + b = b + a
  aa : ∀ a b c : R, a + b + c = a + (b+c)
  na : ∀ a : R, -a + a = 0
  ma : ∀ a b c : R, a * b * c = a * (b*c)
  mo : ∀ a : R, a * 1 = a
  om : ∀ a : R, 1 * a = a
  ml : ∀ a b c : R, a * (b+c) = a*b + a*c
  mr : ∀ a b c : R, (a+b) * c = a*c + b*c
  zm : ∀ a : R, 0 * a = 0
  mz : ∀ a : R, a * 0 = 0

theorem neg_mult (h : Laws R) (x : R) (i : Int) : mult x (-i) = -mult x i := by
  have uniq {a b : R} (e : a + b = 0) : a = -b := by
    rw [← h.az a,← h.na b, h.ac (-b) b,← h.aa,e,h.ac,h.az]
  cases i with
  | ofNat n =>
    cases n with
    | zero => exact uniq (h.az 0)
    | succ => rfl
  | negSucc n => exact uniq ((h.ac _ _).trans (h.na _))

def number : Nat → R
  | 0 => 0
  | 1 => 1
  | k+2 => number (k+1) + 1

theorem number_eq (h : Laws R) (n : Nat) : number n = times (1:R) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => exact ((h.ac 0 1).trans (h.az _)).symm
    | succ n => rw [number,times,ih]

@[implicit_reducible] def ring (h : Laws R) : Ring R where
  natCast := ⟨times (1:R)⟩
  ofNat n := ⟨number n⟩
  nsmul := ⟨fun i x => times x i⟩
  npow := ⟨power⟩
  sub a b := a + -b
  intCast := ⟨mult (1:R)⟩
  zsmul := ⟨fun i x => mult x i⟩
  add_zero := h.az
  add_comm := h.ac
  add_assoc := h.aa
  mul_assoc := h.ma
  mul_one := h.mo
  one_mul := h.om
  left_distrib := h.ml
  right_distrib := h.mr
  zero_mul := h.zm
  mul_zero := h.mz
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  neg_add_cancel := h.na
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i a := neg_mult h a i
  intCast_neg i := neg_mult h _ i
  ofNat_succ a := by cases a with
    | zero => exact ((h.ac 0 1).trans (h.az _)).symm
    | succ => rfl
  ofNat_eq_natCast := number_eq h
  intCast_ofNat := fun n => (number_eq h n).symm
  nsmul_eq_natCast_mul n a := by
    change times a n = times (1:R) n * a
    induction n with
    | zero => exact (h.zm a).symm
    | succ n ih => rw [times,times,ih,h.mr,h.om]

end Build
end StarWords

namespace StarWords
open Lean.Grind
variable {A B R S : Type} [Ring R] [Ring S]

def sum (f : A → R) : List A → R
  | [] => 0
  | a::l => f a + sum f l

@[simp] theorem sum_nil (f : A → R) : sum f [] = 0 := rfl
@[simp] theorem sum_cons (f : A → R) (a : A) (l : List A) :
    sum f (a::l) = f a + sum f l := rfl

theorem sum_eq {f g : A → R} {l : List A} (eq : ∀ a ∈ l, f a = g a) :
    sum f l = sum g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sum,sum,eq a List.mem_cons_self,ih (fun x hx => eq x (by simp [hx]))]

theorem sum_zero {f : A → R} {l : List A} (h : ∀ a ∈ l, f a = 0) : sum f l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sum,h a List.mem_cons_self,ih (fun t ht => h t (by simp [ht]))]
    grind

theorem sum_add (l : List A) (f g : A → R) :
    sum (fun a => f a + g a) l = sum f l + sum g l := by
  induction l <;> simp only [sum_nil,sum_cons, *] <;> grind

theorem sum_neg (l : List A) (f : A → R) : sum (fun a => -f a) l = -sum f l := by
  induction l <;> simp only [sum_nil,sum_cons, *] <;> grind

theorem sum_sub (l : List A) (f g : A → R) :
    sum (fun a => f a - g a) l = sum f l - sum g l := by
  simp only [Ring.sub_eq_add_neg,sum_add,sum_neg]

theorem sum_lead (l : List A) (a : R) (f : A → R) :
    sum (fun i => a*f i) l = a * sum f l := by
  induction l <;> simp only [sum_nil,sum_cons, *,Semiring.mul_zero,Semiring.left_distrib]

theorem sum_last (l : List A) (f : A → R) (a : R) :
    sum (fun i => f i * a) l = sum f l * a := by
  induction l <;> simp only [sum_nil,sum_cons, *,Semiring.zero_mul,Semiring.right_distrib]

theorem sum_sum (l : List A) (s : List B) (f : A → B → R) :
    sum (fun i => sum (f i) s) l = sum (fun j => sum (fun i => f i j) l) s := by
  induction l with
  | nil => exact (sum_zero (fun _ _ => rfl)).symm
  | cons a l ih => simp only [sum_cons,ih,sum_add]

theorem sum_split (l s : List A) (f : A → R) :
    sum f (l++s) = sum f l + sum f s := by
  induction l <;> simp only [List.nil_append,List.cons_append,sum_nil,sum_cons, *] <;> grind

theorem sum_apply (l : List A) (f : A → R) (p : R → S) (z : p 0 = 0)
    (add : ∀ a b, p (a+b) = p a + p b) : p (sum f l) = sum (fun i => p (f i)) l := by
  induction l with
  | nil => exact z
  | cons a l ih => rw [sum,sum,add,ih]

theorem sum_single {l : List A} {k : A} (nd : l.Nodup) (mem : k ∈ l)
    (f : A → R) (off : ∀ i ∈ l, i ≠ k → f i = 0) : sum f l = f k := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨ne,nu⟩ := List.nodup_cons.mp nd
    rw [sum]
    by_cases eq : a = k
    · subst a
      rw [sum_zero (f:=f) (l:=l) (fun i hi => off i (by simp [hi]) (fun e => ne (e ▸ hi)))]
      grind
    · rw [off a List.mem_cons_self eq, ih nu ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
        (fun i hi => off i (by simp [hi]))]
      grind

theorem fin_single {n : Nat} (i : Fin n) (f : Fin n → R)
    (off : ∀ j, j ≠ i → f j = 0) : sum f (List.finRange n) = f i := by
  apply sum_single _ (List.mem_finRange i) _ (fun j _ => off j)
  exact MatrixWords.indices n

theorem sum_closed {P : R → Prop} {l : List A} {f : A → R} (z : P 0)
    (add : ∀ {x y}, P x → P y → P (x+y))
    (mem : ∀ i ∈ l, P (f i)) : P (sum f l) := by
  induction l with
  | nil => exact z
  | cons i l ih => exact add (mem _ List.mem_cons_self) (ih (fun a h => mem _ (by simp [h])))

end StarWords
