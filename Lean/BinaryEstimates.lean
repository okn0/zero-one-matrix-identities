import GroupedZones

/-! Uniform estimates for binary rows, with every logarithm replaced
by an integral power comparison. No asymptotic limit is needed. -/
namespace MatrixWords.Binary
variable {q p x R n k D a b i j : Nat} {w : Word}

theorem power_product (ha : a ≤ x^i) (hb : b ≤ x^j) : a*b ≤ x^(i+j) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul ha hb

theorem power_extra (hx : 9 ≤ x) (ha : a ≤ x^i) : 9*a ≤ x^(i+1) := by
  rw [Nat.pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul ha hx

theorem width_small (hx : 9 ≤ x) (hp : 2 ≤ p) (le : p ≤ x) :
    width p ≤ x^7 := by
  have h := Nat.pow_le_pow_right (show 0 < p by omega) (show 1 ≤ 5 by omega)
  rw [Nat.pow_one] at h
  have m := Nat.pow_le_pow_left le 5
  have b : 9*(9*p^5) ≤ x^7 := power_extra hx (power_extra hx m)
  unfold width cutoff
  omega

theorem base_small (hp : 2 ≤ p) (hx : 9 ≤ x) (le : p ≤ x) (defx : x=(q+1)^p) :
    base p q ≤ x^40 := by
  have size := width_small hx hp le
  have small : cutoff p+1 ≤ x^7 := by unfold width at size; omega
  have pat : (allPatterns p q).length ≤ x^32 := by
    apply Nat.le_trans (universe_size p q)
    rw [Nat.mul_comm 25 p,Nat.pow_mul,← defx]
    exact power_product (Nat.le_refl (x^25)) small
  exact power_product pat (power_product size (by simpa using le : p ≤ x^1))

theorem fixed_cost (hp : 2 ≤ p) (hx : 9 ≤ x) (le : p ≤ x) (defx : x=(q+1)^p) :
    zoneFee p q ≤ x^50 ∧ 2*base p q*jump p ≤ x^50 := by
  have size := width_small hx hp le
  have lm : limit p ≤ x^7 := by unfold limit; unfold width at size; omega
  have px : p ≤ x^1 := by simpa using le
  have cost : limit p*p ≤ x^8 := power_product lm px
  have jp : jump p ≤ x^9 := by
    have : 9*x^8 ≤ x^9 := power_extra hx (Nat.le_refl _)
    have := Nat.one_le_pow 8 x (by omega)
    unfold jump; omega
  have ef : endFee p ≤ x^9 := by
    have : 9*x^8 ≤ x^9 := power_extra hx (Nat.le_refl _)
    have := Nat.le_trans px (Nat.pow_le_pow_right (show 0<x by omega) (by decide : 1 ≤ 8))
    rw [endFee,Nat.mul_assoc,Nat.mul_comm p (limit p)]
    omega
  have bp := base_small hp hx le defx
  constructor
  · have := Nat.le_trans ef (Nat.pow_le_pow_right (show 0<x by omega) (by decide : 9 ≤ 40))
    have hi : 9*x^40 ≤ x^50 := Nat.le_trans (power_extra hx (Nat.le_refl _))
      (Nat.pow_le_pow_right (by omega) (by decide))
    unfold zoneFee; omega
  · have hi : 9*(base p q*jump p) ≤ x^50 := power_extra hx (power_product bp jp)
    rw [Nat.mul_assoc]
    omega

theorem slack_small (hp : 2 ≤ p) (hx : 9 ≤ x) (le : p ≤ x) :
    slack p (x^50) ≤ x^52 := by
  have size := width_small hx hp le
  have lm : limit p ≤ x^7 := by unfold limit; unfold width at size; omega
  have px : p ≤ x^1 := by simpa using le
  have m : limit p*(limit p*p) ≤ x^50 :=
    Nat.le_trans (power_product lm (power_product lm px))
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hi : limit p ≤ x^50 :=
    Nat.le_trans lm (Nat.pow_le_pow_right (by omega) (by decide))
  have large := Nat.one_le_pow 50 x (by omega)
  have strong : (ranks p (x^50) []).scale + limit p + 1 ≤ x^51 := by
    change 2*(x^50+limit p*(limit p*p)+1)+limit p+1 ≤ x^51
    have : 9*x^50 ≤ x^51 := power_extra hx (Nat.le_refl _)
    omega
  have := Nat.mul_le_mul strong le
  rw [Nat.succ_mul] at this
  rw [slack,Nat.pow_succ x 51]
  omega

theorem first_cost (hp : 2 ≤ p) (hx : 9 ≤ x) (le : p ≤ x) (defx : x=(q+1)^p) :
    p+2*(x^50)*base p q*slack p (x^50) ≤ (x^50)^3 := by
  have h : x^50*base p q*slack p (x^50) ≤ x^142 :=
    power_product (power_product (Nat.le_refl _) (base_small hp hx le defx))
      (slack_small hp hx le)
  have k : 9*(x^50*base p q*slack p (x^50)) ≤ x^150 :=
    Nat.le_trans (power_extra hx h) (Nat.pow_le_pow_right (by omega) (by decide))
  have k' : 9*p ≤ x^150 := Nat.le_trans (power_extra hx (by simpa using le : p ≤ x^1))
    (Nat.pow_le_pow_right (by omega) (by decide))
  rw [← Nat.pow_mul,show 50*3=150 by decide,
    show 2*x^50*base p q*slack p (x^50) = 2*(x^50*base p q*slack p (x^50)) by ac_rfl]
  omega

theorem total_cost (hp : 2 ≤ p) (hx : 9 ≤ x) (le : p ≤ x) (defx : x=(q+1)^p)
    (defR : R=x^50) (fit : R^3 ≤ D) :
    p + 2*R*base p q*slack p R + 7*D + (D/(R*R)+1)*groupFee p q R ≤ 12*D := by
  have top : p + 2*R*base p q*slack p R ≤ D := by
    apply Nat.le_trans _ fit
    rw [defR]
    exact first_cost hp hx le defx
  have small : R*R ≤ D := by
    rw [← Nat.pow_two]
    exact Nat.le_trans (Nat.pow_le_pow_right (by rw [defR]; exact Nat.pow_pos (by omega))
      (by decide)) fit
  obtain ⟨z,c⟩ := fixed_cost hp hx le defx
  rw [← defR] at z c
  have g : groupFee p q R ≤ 2*(R*R) := by
    rw [groupFee,show 2*R*base p q*jump p = R*(2*base p q*jump p) by ac_rfl]
    have := Nat.mul_le_mul_left R c
    have := Nat.mul_le_mul_left R z
    omega
  have groups := Nat.mul_le_mul_left (D/(R*R)+1) g
  rw [Nat.mul_left_comm _ 2, Nat.succ_mul _ (R*R)] at groups
  have := Nat.div_mul_le_self D (R*R)
  omega

theorem scaled_separation (hq : 2 ≤ q) (hp : 2 ≤ p)
    (fit : (q+1)^(150*p) ≤ D) (budget : 12*D ≤ p*n)
    (len : w.length ≤ D) (hw : ∀ a ∈ w, a < q) : Separates n w := by
  let x := (q+1)^p
  let R := x^50
  have hx : 9 ≤ x :=
    Nat.le_trans (by decide : 9 ≤ 3^2) (Nat.le_trans
      (Nat.pow_le_pow_left (by omega : 3 ≤ q+1) _) (Nat.pow_le_pow_right (by omega) hp))
  have pos : 0 < R := Nat.pow_pos (by omega)
  have le : p ≤ x := Nat.le_trans (Nat.le_succ _) (short_powers hq hp).1
  have hd : R^3 ≤ D := by
    unfold R x
    rw [← Nat.pow_mul,← Nat.pow_mul,show p*(50*3)=150*p by omega]
    exact fit
  have cost := total_cost hp hx le (q:=q) rfl (R:=R) rfl hd
  apply groups_separate (R:=R) (b:=D/(R*R)+1) hp (by omega) hw
  · rw [Nat.mul_comm]
    exact Nat.le_trans len (Nat.le_of_lt (Nat.lt_mul_div_succ D (Nat.mul_pos pos pos)))
  · omega

theorem plain_separation (size : w.length < n) : Separates n w := by
  let e : Series := fun v => if v=[] then 1 else 0
  have draw : Draw [e] e := .single List.mem_cons_self
  let V := [e] ++ stairs w e
  have closed : Closed V := by
    intro f mem
    rcases List.mem_append.mp mem with hm|hm
    · have eq := List.mem_singleton.mp hm
      subst f
      intro a
      exact Draw.zero V
    · exact wire _ draw _ hm
  have mem : delay w e ∈ V := by
    cases w with
    | nil => exact List.mem_cons_self
    | cons a u => exact List.mem_append_right _ List.mem_cons_self
  have sz : V.length ≤ n := by simp only [V,List.length_append,stairs_size,
    List.length_cons,List.length_nil]; omega
  refine ⟨_,realize closed mem sz,by simp [delay_test,e],?_⟩
  intro v h
  rcases h with lt|⟨he,gt⟩
  · exact too_long lt e
  · have ne : v ≠ w := fun eq => List.lt_irrefl _ (eq ▸ gt)
    rw [delay_test,← he,List.take_length,if_neg ne]

/-- At every alphabet size and every degree, including degree zero. -/
theorem logarithmic_separation (hq : 2 ≤ q) (order : q^k ≤ n)
    (size : 4096*D ≤ (k+1)*n) (len : w.length ≤ D) (hw : ∀ a ∈ w, a < q) :
    Separates n w := by
  by_cases small : D < n
  · exact plain_separation (by omega)
  have pos := Nat.le_trans (Nat.one_le_pow k q (by omega)) order
  have large : 3000 ≤ k := by
    apply Classical.byContradiction
    intro bad
    have bound := Nat.mul_le_mul_right n (show k+1 ≤ 3000 by omega)
    omega
  let p := k/300
  have hp : 2 ≤ p := by unfold p; omega
  have fit : (q+1)^(150*p) ≤ D := by
    have le : q+1 ≤ q^2 := by
      have := Nat.mul_le_mul_right q hq
      rw [Nat.pow_two]
      omega
    apply Nat.le_trans (Nat.pow_le_pow_left le _)
    rw [← Nat.pow_mul]
    apply Nat.le_trans _ (Nat.le_trans order (by omega))
    exact Nat.pow_le_pow_right (by omega) (by unfold p; omega)
  have pay : 12*D ≤ p*n := by
    have bound := Nat.mul_le_mul_right n (show k+1 ≤ 330*p by unfold p; omega)
    rw [Nat.mul_assoc] at bound
    omega
  exact scaled_separation hq hp fit pay len hw

#print axioms total_cost
#print axioms plain_separation
#print axioms logarithmic_separation
end MatrixWords.Binary
