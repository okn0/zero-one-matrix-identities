import ExteriorWalks

/-! The two-row alternating identity kills the high terms in the
product of a matrix resolvent with its scalar trace minus itself. -/
namespace StarWords
open Lean.Grind
variable {n : Nat} {A R : Type} {F U V Z : Box n A}

namespace Sq
theorem full_mul_at (hF : Hom false F) (hU : Hom false U) (V : Box n A) (i j : Fin n) :
    (U*(F*V).full) i j =
    sum (fun v => sum (fun u => F v u * (U i j * V u v)) (List.finRange n)) (List.finRange n) := by
  rw [full,mul_scalar]
  simp only [tr,at_mul,← sum_lead]
  apply sum_eq
  intro v _
  apply sum_eq
  intro u _
  rw [← Semiring.mul_assoc, (hU i j).even (hF v u),Semiring.mul_assoc]

theorem triple_at (hF : Hom false F) (hU : Hom false U) (V : Box n A) (i j : Fin n) :
    (U*(F*V)) i j =
    sum (fun v => sum (fun u => F v u * (U i v * V u j)) (List.finRange n)) (List.finRange n) := by
  simp only [at_mul,← sum_lead]
  apply sum_eq
  intro v _
  apply sum_eq
  intro u _
  rw [← Semiring.mul_assoc, (hU i v).even (hF v u),Semiring.mul_assoc]
end Sq

def pairTerm (Z F : Box n A) (a b : Nat) : Box n A :=
  let T := F * ((Z*Z)^b)
  ((Z*Z)^a) * (T.full-T)

theorem Hom.high_vanish (hz : Hom true Z) (hf : Hom false F) {k : Nat}
    (tall : n < k+2) :
    sum (fun a => pairTerm Z F a (k-a)) (List.range (k+1)) = 0 := by
  have hi : Hom false (Z*Z) := hz.mul hz
  apply Sq.ext
  intro i j
  have distrib (P Q S : Box n A) : P*(Q-S) = P*Q-P*S := by grind
  simp only [pairTerm,Sq.at_sum,Sq.at_zero,distrib,Sq.at_sub,Sq.full_mul_at hf (hi.even_pow _),
    Sq.triple_at hf (hi.even_pow _),sum_sub]
  have e (v : Fin n) :
      sum (fun a => sum (fun u => F v u * (((Z*Z)^a) i j * ((Z*Z)^(k-a)) u v))
        (List.finRange n)) (List.range (k+1)) =
      sum (fun a => sum (fun u => F v u * (((Z*Z)^a) i v * ((Z*Z)^(k-a)) u j))
        (List.finRange n)) (List.range (k+1)) := by
    rw [sum_sum (List.range _),sum_sum (List.range _)]
    apply sum_eq
    intro u _
    rw [sum_lead,sum_lead,hz.two_rows i j u v k tall]
  rw [sum_sum (List.range _),sum_sum (List.range _)]
  simp only [← e]
  grind

variable [Ring R]
def geo (t : Nat) (a : R) := sum (fun j => a^j) (List.range t)

theorem geo_succ (t : Nat) (a : R) : geo (t+1) a = geo t a + a^t := by
  unfold geo
  rw [List.range_succ,sum_split];simp [Semiring.add_zero]

theorem geo_left (t : Nat) (a : R) : (1-a)*geo t a = 1-a^t := by
  induction t with
  | zero =>
    rw [Semiring.pow_zero]
    change (1-a)*0 = _
    grind
  | succ t ih =>
    rw [geo_succ,Semiring.left_distrib,ih,power_left]
    grind

theorem geo_right (t : Nat) (a : R) : geo t a*(1-a) = 1-a^t := by
  induction t with
  | zero =>
    rw [Semiring.pow_zero]
    change 0*(1-a) = _
    grind
  | succ t ih =>
    rw [geo_succ,Semiring.right_distrib,ih,Semiring.pow_succ]
    grind

theorem Hom.geoG (h : Hom false Z) (t : Nat) : Hom false (geo t Z) :=
  Hom.sumG fun i _ => h.even_pow i

theorem pow_after {x : R} {k d : Nat} (zero : x^k=0) (le : k ≤ d) : x^d=0 := by
  rw [← Nat.add_sub_of_le le,Semiring.pow_add,zero,Semiring.zero_mul]

theorem sum_map {B C : Type} (l : List B) (f : B → C) (g : C → R) :
    sum g (l.map f) = sum (fun i => g (f i)) l := by
  induction l <;> simp [*]

theorem sum_range_shift (m a : Nat) (f : Nat → R) :
    sum f (List.range (a+m)) = sum f (List.range a) +
    sum (fun i => f (a+i)) (List.range m) := by
  induction m with
  | zero => simp [Semiring.add_zero]
  | succ m ih =>
    rw [← Nat.add_assoc,List.range_succ,sum_split,ih,List.range_succ (n:=m),sum_split]
    simp only [sum_cons,sum_nil,Semiring.add_assoc]

theorem range_extend {a b : Nat} (f : Nat → R) (le : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → f i = 0) :
    sum f (List.range b) = sum f (List.range a) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [sum_range_shift,sum_zero (l:=List.range d) (f:=fun i => f (a+i))
    (fun i hi => h _ (by omega) (by have := List.mem_range.mp hi; omega))]
  grind

theorem antidiagonals (h : Nat → Nat → R) (n : Nat) (z : ∀ i j, n ≤ i ∨ n ≤ j → h i j = 0) :
    sum (fun i => sum (h i) (List.range n)) (List.range n) =
    sum (fun k => sum (fun i => h i (k-i)) (List.range (k+1))) (List.range (2*n)) := by
  let H (i k : Nat) : R := if i ≤ k then h i (k-i) else 0
  have row (i : Nat) (hi : i < n) :
      sum (H i) (List.range (2*n)) = sum (h i) (List.range n) := by
    rw [range_extend (H i) (show i+n ≤ 2*n by omega) (fun a ha _ => by
        simp only [H,if_pos (by omega : i ≤ a)]; exact z _ _ (.inr (by omega))),
      sum_range_shift n i, sum_zero (l:=List.range i) (f:=H i)
        (fun j hj => by have := List.mem_range.mp hj; simp [H,show ¬i≤j by omega])]
    simp only [H,Nat.le_add_right,if_true,Nat.add_sub_cancel_left]
    grind
  have col (k : Nat) :
      sum (fun i => H i k) (List.range n) = sum (fun i => h i (k-i)) (List.range (k+1)) := by
    rw [← range_extend (fun i => H i k) (show n ≤ n+(k+1) by omega)
      (fun a ha _ => by simp [H,z _ _ (Or.inl ha)])]
    rw [range_extend (fun i => H i k) (show k+1 ≤ n+(k+1) by omega)
      (fun a ha _ => by simp [H,show ¬a≤k by omega])]
    apply sum_eq; intro i hi; have := List.mem_range.mp hi
    exact if_pos (by omega)
  rw [← sum_eq (g:=fun i => sum (h i) (List.range n))
    (l:=List.range n) (f:=fun i => sum (H i) (List.range (2*n)))
    (fun i hi => row i (List.mem_range.mp hi)),sum_sum]
  exact sum_eq fun k _ => col k

def lower (Z F : Box n A) :=
  sum (fun k => sum (fun a => pairTerm Z F a (k-a)) (List.range (k+1))) (List.range (n-1))

theorem Hom.truncated (hz : Hom true Z) (hf : Hom false F) :
    let U := geo n (Z*Z)
    let R := F*U
    U * (R.full - R) = lower Z F := by
  dsimp only
  have zero (a b : Nat) (ge : n ≤ a ∨ n ≤ b) : pairTerm Z F a b = 0 := by
    rcases ge with ge|ge
    · simp only [pairTerm,pow_after hz.even_zero ge,Semiring.zero_mul]
    · have z : (0:Box n A).full = 0 := by
        apply Sq.ext; intro i j
        rw [Sq.full,Sq.tr,sum_zero (f:=fun i => (0:Box n A) i i) (fun _ _ => rfl)]
        simp
      simp only [pairTerm,pow_after hz.even_zero ge,Semiring.mul_zero,z]
      grind
  unfold lower
  rw [← range_extend (fun k => sum (fun a => pairTerm Z F a (k-a)) (List.range (k+1)))
    (show n-1 ≤ 2*n by omega) (fun k ge _ => hz.high_vanish hf (by omega)),
    ← antidiagonals _ n zero]
  have z : (0:Box n A).full = 0 := by
    apply Sq.ext; intro i j
    rw [Sq.full,Sq.tr,sum_zero (f:=fun i => (0:Box n A) i i) (fun _ _ => rfl)]
    simp
  have add (X Y : Box n A) : (X+Y).full = X.full + Y.full := by
    rw [Sq.full,Sq.tr_add,Sq.scalar_add]; rfl
  let U := geo n (Z*Z)
  rw [show (geo n (Z*Z))*( (F * geo n (Z*Z)).full - F * geo n (Z*Z)) =
        sum (fun i => (Z*Z)^i * ((F*U).full-F*U)) (List.range n) from (sum_last _ _ _).symm]
  apply sum_eq
  intro i _
  unfold U geo
  rw [← sum_lead,sum_apply _ _ Sq.full z add,← sum_sub,← sum_lead]
  rfl

#print axioms Hom.truncated
end StarWords
