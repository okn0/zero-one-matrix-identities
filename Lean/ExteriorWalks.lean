import ExteriorSigns

/-! From the integral identities of alternating paths to identities
of matrices whose entries are odd exterior elements. -/
namespace StarWords
open Lean.Grind MatrixWords MatrixWords.AL
variable {R A : Type} {n : Nat} {Z : Box n A}

theorem power_left [Ring R] (x : R) (k : Nat) : x^(k+1) = x*x^k := by
  rw [Nat.add_comm,Semiring.pow_add,Semiring.pow_one]

theorem power_even [Ring R] (x : R) (k : Nat) : x^(2*k) = (x*x)^k := by
  induction k with
  | zero => rw [Nat.mul_zero,Semiring.pow_zero,Semiring.pow_zero]
  | succ k ih =>
    rw [Nat.mul_succ,Semiring.pow_add,ih,Semiring.pow_two,Semiring.pow_succ (x*x)]

def walk (Z : Box n A) : Steps n → Op A
  | [] => 1
  | (i,j)::w => Z i j * walk Z w

theorem walk_append (Z : Box n A) (l w : Steps n) :
    walk Z (l++w) = walk Z l * walk Z w := by
  induction l with
  | nil => simp [walk,Semiring.one_mul]
  | cons a l ih =>
    cases a
    simp only [List.cons_append,walk,ih,Semiring.mul_assoc]

def test (Z : Box n A) (P : Op A) (f : Form A) (l : List A) : Test n :=
  fun w => (P * walk Z w) f l

theorem walk_alt (hz : Hom true Z) (P : Op A) (f : Form A) (l : List A) :
    Skew (test Z P f l) := by
  rintro u ⟨i,j⟩ ⟨k,m⟩ v
  have e : walk Z (u++(i,j)::(k,m)::v) = -walk Z (u++(k,m)::(i,j)::v) := by
    rw [walk_append,walk_append]
    simp only [walk]
    rw [← Semiring.mul_assoc (Z i j), (hz i j).odd (hz k m)]
    grind
  simp only [test,e,Ring.mul_neg,Op.neg_act]

theorem walk_paths (Z : Box n A) (P : Op A) (f : Form A) (l : List A)
    (k : Nat) (i j : Fin n) :
    paths k i j (test Z P f l) = test Z (P * (Z^k) i j) f l := by
  induction k generalizing i P with
  | zero =>
    rw [paths,Semiring.pow_zero,Sq.at_one]
    split
    · rw [Semiring.mul_one]
    · funext w; simp [test,Semiring.mul_zero,Semiring.zero_mul]
  | succ k ih =>
    funext w
    have h (t : Fin n) : front (i,t) (test Z P f l) = test Z (P * Z i t) f l := by
      funext s; simp only [front,test,walk,Semiring.mul_assoc]
    simp only [paths,h,ih]
    rw [power_left,Sq.at_mul]
    simp only [test,← sum_lead,← sum_last,Op.sum_act,Semiring.mul_assoc]

theorem Hom.nilpotent (hz : Hom true Z) : Z^(2*n)=0 := by
  apply Sq.ext; intro i j
  apply Op.ext; intro f l
  have zero := alternating_walks (walk_alt hz 1 f l) i j []
  rw [walk_paths] at zero
  rw [Sq.at_zero,Op.zero_act]
  simpa only [test,walk,Semiring.mul_one,Semiring.one_mul] using zero

theorem Hom.even_zero (hz : Hom true Z) : (Z*Z)^n=0 := by
  rw [← power_even,hz.nilpotent]

theorem pair_eval (hz : Hom true Z) (i j u v : Fin n)
    (f : Form A) (l : List A) (a c : Nat) :
    pairMinor i j u v (test Z 1 f l) [] a c =
      (((Z*Z)^a) i j * ((Z*Z)^c) u v - ((Z*Z)^a) i v * ((Z*Z)^c) u j) f l := by
  have even : Hom false (Z*Z) := hz.mul hz
  simp only [pairMinor,minor,pick,if_true,Int.sub_zero]
  simp only [walk_paths]
  simp only [test,walk,Semiring.mul_one,Semiring.one_mul,power_even,Op.sub_act]
  rw [((even.even_pow c) u v).even ((even.even_pow a) i j)]

theorem line_total (F : Nat → Nat → Int) (k a c : Nat) :
    lineSum F a c k = total (fun t => F (a+t) (c+(k-t))) (List.range (k+1)) := by
  induction k generalizing a with
  | zero => simp [lineSum]
  | succ k ih =>
    rw [lineSum,List.range_succ_eq_map, total_cons,tot_map, ih]
    simp only [Nat.add_zero,Nat.sub_zero,Nat.succ_sub_succ_eq_sub,Nat.add_assoc]
    congr 1
    exact tot_congr (fun i _ => by rw [Nat.add_comm 1 i])

theorem Hom.two_rows (hz : Hom true Z) (i j u v : Fin n) (k : Nat)
    (lt : n < k+2) :
    sum (fun a => ((Z*Z)^a) i j * ((Z*Z)^(k-a)) u v) (List.range (k+1)) =
    sum (fun a => ((Z*Z)^a) i v * ((Z*Z)^(k-a)) u j) (List.range (k+1)) := by
  apply Op.ext; intro f l
  have h := two_vanish (walk_alt hz 1 f l) i j u v [] k lt
  rw [line_total] at h
  simp only [Nat.zero_add,pair_eval hz,Op.sub_act,tot_sub] at h
  rw [Op.sum_act,Op.sum_act]
  exact Int.sub_eq_zero.mp h

#print axioms Hom.two_rows
#print axioms Hom.nilpotent
end StarWords
