import MatrixCongruence

/-! Lifting one separated diagonal by integer congruences. -/
namespace CentralWords
open MatrixWords
variable {n : Nat} {m r : Int} {X S : ZM n} {d l : Fin n → Int}

structure Separated (m : Int) (d : Fin n → Int) : Prop where
  large : 2 ≤ m
  inverse : ∀ i j, i ≠ j → ∃ a, ModEq m ((d i - d j) * a) 1

theorem Separated.correct (sep : Separated m d) (E : ZM n) :
    ∃ T : ZM n, ∀ i j, ModEq m (E i j + d i * T i j)
      (diag (fun k => E k k) i j + T i j * d j) := by
  let T : ZM n := fun i j =>
    if h : i = j then 0 else -(Classical.choose (sep.inverse i j h)) * E i j
  refine ⟨T,?_⟩
  intro i j
  by_cases h : i = j
  · subst j
    simp [T,diag,ModEq.refl]
  · let a := Classical.choose (sep.inverse i j h)
    have ha : ModEq m ((d i-d j)*a) 1 := Classical.choose_spec (sep.inverse i j h)
    have u : T i j = -a * E i j := dif_neg h
    rw [u,diag,if_neg h]
    unfold ModEq at *
    rw [show E i j + d i * (-a * E i j) - (0 + -a * E i j * d j)
          = ((d i - d j)*a - 1) * (-E i j) by grind]
    exact Int.dvd_mul_of_dvd_left ha

def CloseDiag (m : Int) (l d : Fin n → Int) : Prop := ∀ i, ModEq m (l i) (d i)

theorem lift_step (sep : Separated m d)
    (hd : Near m X (diag d)) (hs : Near m S (scalar 1))
    (hl : CloseDiag m l d) (hr : m ∣ r)
    (h : Near r (X ⬝ S) (S ⬝ diag l)) :
    ∃ (S' : ZM n) (l' : Fin n → Int),
      Near m S' (scalar 1) ∧ CloseDiag m l' d ∧
        Near (r*m) (X ⬝ S') (S' ⬝ diag l') := by
  obtain ⟨E,hE⟩ := h.factor
  obtain ⟨T,hT⟩ := sep.correct E
  let e := fun i => E i i
  let l' := fun i => l i + r * e i
  have hl' : CloseDiag m l' d := by
    intro i
    apply ModEq.trans (b := l i) _ (hl i)
    unfold ModEq l'
    rw [show l i + r * e i - l i = r * e i by omega]
    exact Int.dvd_mul_of_dvd_left hr
  refine ⟨inc S r T,l',(Near.inc_self hr S T).trans hs,hl',?_⟩
  have hL := hd.mul (Near.refl m T)
  have hR := hs.mul (Near.refl m (diag e))
  rw [one_times] at hR
  have dd : diag l' = inc (diag l) r (diag e) := by
    funext i j
    by_cases u : i = j <;> simp [diag,l',inc,u]
  intro i j
  have h1 : ModEq m ((X ⬝ T) i j) (d i * T i j) := by
    simpa only [diag_times] using hL i j
  have h2 : ModEq m ((T ⬝ diag l') i j) (T i j * d j) := by
    rw [times_diag]
    exact (ModEq.refl m _).mul (hl' j)
  have h3 : ModEq m (E i j + (X ⬝ T) i j)
      ((S ⬝ diag e) i j + (T ⬝ diag l') i j) :=
    ((ModEq.refl m _).add h1).trans ((hT i j).trans ((hR i j).add h2).symm)
  have hrm := Int.mul_dvd_mul_left r (show m ∣ _ from h3)
  rw [inc_right,inc_left,hE]
  have step : S ⬝ diag l' = inc (S ⬝ diag l) r (S ⬝ diag e) := by
    rw [dd,inc_right]
  rw [step]
  unfold ModEq inc
  have u : ∀ x y z a b : Int, x + r*y + r*z - (x + r*a + r*b) =
      r * (y+z-(a+b)) := by intros; grind
  rw [u]
  exact hrm

theorem lifted (sep : Separated m d) (hd : Near m X (diag d)) (k : Nat) :
    ∃ (S : ZM n) (l : Fin n → Int),
      Near m S (scalar 1) ∧ CloseDiag m l d ∧
        Near (m^(k+1)) (X ⬝ S) (S ⬝ diag l) := by
  induction k with
  | zero =>
    refine ⟨scalar 1,d,Near.refl _ _,fun i => ModEq.refl _ _,?_⟩
    simpa only [Nat.zero_add,Int.pow_one,times_one,one_times] using hd
  | succ k ih =>
    obtain ⟨S,l,hs,hl,h⟩ := ih
    have hr : m ∣ m^(k+1) := by
      rw [Int.pow_succ, Int.mul_comm]
      exact Int.dvd_mul_right _ _
    rw [Int.pow_succ m (k+1)]
    exact lift_step sep hd hs hl hr h

theorem right_inverse (hs : Near m S (scalar 1)) (k : Nat) :
    ∃ R : ZM n, Near (m^(k+1)) (S ⬝ R) (scalar 1) := by
  induction k with
  | zero =>
    refine ⟨scalar 1,?_⟩
    simpa only [Nat.zero_add,Int.pow_one,times_one] using hs
  | succ k ih =>
    obtain ⟨R,h⟩ := ih
    obtain ⟨E,he⟩ := h.symm.factor
    refine ⟨inc R (m^(k+1)) E,?_⟩
    have hu := hs.mul (Near.refl m E)
    rw [one_times] at hu
    rw [Int.pow_succ m (k+1),inc_right]
    intro i j
    have v := Int.mul_dvd_mul_left (m^(k+1)) (show m ∣ _ from hu i j)
    have w := congrFun (congrFun he i) j
    unfold ModEq
    rw [w]
    unfold inc
    rw [show ∀ a x b y : Int, a+x*b-(a+x*y) = x*(b-y) from by intros; grind]
    exact v

def Scalar (X : ZM n) := ∃ c, X = scalar c
def ScalarAt (r : Int) (X : ZM n) := ∃ c, Near r X (scalar c)

theorem lift_scalar {p : ZM n → ZM n → ZM n} (hp : Natural p)
    (ok : ∀ l V, Scalar (p (diag l) V))
    (sep : Separated m d) (hd : Near m X (diag d)) (Y : ZM n) (k : Nat) :
    ScalarAt (m^(k+1)) (p X Y) := by
  obtain ⟨S,l,hs,_,hx⟩ := lifted sep hd k
  obtain ⟨R,hr⟩ := right_inverse hs k
  let r := m^(k+1)
  let V := R ⬝ (Y ⬝ S)
  have hy : Near r (Y ⬝ S) (S ⬝ V) := by
    have u := hr.mul (Near.refl r (Y ⬝ S))
    rw [one_times,assoc] at u
    exact u.symm
  have e := hp r X Y (diag l) V S hx hy
  obtain ⟨c,hc⟩ := ok l V
  rw [hc,comm_scalar] at e
  have t := e.mul (Near.refl r R)
  rw [assoc,assoc] at t
  have a := (Near.refl r (p X Y)).mul hr
  have b := (Near.refl r (scalar c)).mul hr
  rw [times_one] at a b
  exact ⟨c,a.symm.trans (t.trans b)⟩

theorem scalar_from_congruences {Z : ZM n}
    (big : ∀ b : Nat, ∃ r : Int, b < r.natAbs ∧ ScalarAt r Z) :
    Scalar Z := by
  by_cases empty : n = 0
  · subst n
    refine ⟨0,?_⟩
    funext i
    exact Fin.elim0 i
  let o : Fin n := ⟨0,by omega⟩
  refine ⟨Z o o,?_⟩
  funext i j
  obtain ⟨r,lt,c,h⟩ := big (Z i j - scalar (Z o o) i j).natAbs
  apply Int.eq_of_sub_eq_zero
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs _ lt
  by_cases hij : i = j
  · subst j
    have u : ModEq r (Z i i) c := by simpa only [scalar,diag,if_true] using h i i
    have v : ModEq r (Z o o) c := by simpa only [scalar,diag,if_true] using h o o
    simpa only [scalar,diag,if_true] using (show r ∣ _ from u.trans v.symm)
  · simpa [scalar,diag,hij,ModEq] using h i j

theorem near_scalar {p : ZM n → ZM n → ZM n} (hp : Natural p)
    (ok : ∀ l V, Scalar (p (diag l) V))
    (sep : Separated m d) (hd : Near m X (diag d)) (Y : ZM n) :
    Scalar (p X Y) := by
  apply scalar_from_congruences
  intro b
  refine ⟨m^(b+1),?_,lift_scalar hp ok sep hd Y b⟩
  rw [Int.natAbs_pow]
  have H := sep.large
  have e : 2 ≤ m.natAbs := by omega
  exact Nat.lt_trans (Nat.lt_succ_self b)
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left e (b+1)))

/-- A separated residue class gives a complete diagonal test for any
integer matrix function preserving simultaneous intertwiners modulo
arbitrary integers. No degree bound on the function is needed. -/
theorem diagonal_test {p : ZM n → ZM n → ZM n} (hp : Natural p)
    (ok : ∀ l V, Scalar (p (diag l) V)) (sep : Separated m d)
    (X Y : ZM n) : Scalar (p X Y) := by
  apply scalar_from_congruences
  intro b
  let a := 1+m*(b : Int)
  let V := fun i j => diag d i j - X i j
  let U := inc X a V
  have h : Near m U (diag d) := by
    intro i j
    unfold ModEq U inc a V
    rw [show ∀ x y z : Int, x + (1+m*z)*(y-x)-y = m*(z*(y-x)) from by intros; grind]
    exact Int.dvd_mul_right _ _
  have ha : Near a X U := (Near.inc_self (Int.dvd_refl a) X V).symm
  have h1 : Near a (X ⬝ scalar 1) (scalar 1 ⬝ U) := by simpa using ha
  have h2 : Near a (Y ⬝ scalar 1) (scalar 1 ⬝ Y) := by
    simpa only [times_one,one_times] using Near.refl a Y
  have e := hp a X Y U Y (scalar 1) h1 h2
  obtain ⟨c,hc⟩ := near_scalar hp ok sep h Y
  rw [times_one,one_times,hc] at e
  refine ⟨a,?_,c,e⟩
  have H := sep.large
  have t := Int.mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) (Int.natCast_nonneg b)
  unfold a
  omega

theorem sep_four : Separated 5 (fun i : Fin 4 => (i.val : Int)) := by
  constructor
  · decide
  · intro i j h
    have t : i.val ≠ j.val := fun e => h (Fin.ext e)
    have z : (i.val : Int) - j.val = -3 ∨ (i.val : Int) - j.val = -2 ∨
        (i.val : Int) - j.val = -1 ∨ (i.val : Int) - j.val = 1 ∨
        (i.val : Int) - j.val = 2 ∨ (i.val : Int) - j.val = 3 := by omega
    rcases z with u|u|u|u|u|u
    · exact ⟨3,by rw [u]; unfold ModEq; decide⟩
    · exact ⟨2,by rw [u]; unfold ModEq; decide⟩
    · exact ⟨4,by rw [u]; unfold ModEq; decide⟩
    · exact ⟨1,by rw [u]; unfold ModEq; decide⟩
    · exact ⟨3,by rw [u]; unfold ModEq; decide⟩
    · exact ⟨2,by rw [u]; unfold ModEq; decide⟩

#print axioms diagonal_test
end CentralWords
