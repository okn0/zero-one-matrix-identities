import WordCover

/-!
Explicit logarithmic bound with integral exponents only. The constants
are deliberately loose. The small parameter range uses a simple path.
-/
namespace MatrixWords
variable {q p k n D : Nat} {w : Word}

theorem linear_record (w : Word) : Certificate w (w.length+1) := by
  let u : Port Key := finalCut 0 []
  let T : Catalog Key := fun _ => [w]
  have occ : occurs (T u.1) w := ⟨w,List.mem_cons_self,Nat.le_refl _,by simp [ending]⟩
  refine ⟨atRow T u w,gate u,lane T u w,
    atRow T u w :: (lane T u w).map Edge.dst,⟨lane_walk _ _ _,?_⟩,
    lane_word _ _ _,List.mem_cons_self,?_,by simp⟩
  · intro es h per
    have len : es.length = w.length := per.length_eq.trans (lane_length _ _ _)
    have win := interior_max occ (Nat.le_of_eq len.symm) h
      (fun e he => lane_allowed (per.mem_iff.mp he) occ (fun _ => Nat.le_refl _))
    rw [List.take_of_length_le (Nat.le_of_eq len)] at win
    rwa [lane_word]
  · intro e he
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,he,rfl⟩)

theorem short_powers (hq : 2 ≤ q) (hp : 2 ≤ p) :
    p+1 ≤ (q+1)^p ∧ 2*p ≤ (q+1)^p ∧ 24 ≤ (q+1)^(2*p) := by
  have h : p+1 ≤ (q+1)^p :=
    Nat.le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) _)
  have two : 2*p ≤ 2^p := by
    cases p with
    | zero => simp
    | succ m =>
      have h' : m < 2^m := Nat.lt_two_pow_self
      rw [Nat.pow_succ]
      omega
  refine ⟨h,Nat.le_trans two (Nat.pow_le_pow_left (by omega) _),?_⟩
  exact Nat.le_trans (by decide : 24 ≤ 3^4)
    (Nat.le_trans (Nat.pow_le_pow_left (by omega : 3 ≤ q+1) _)
      (Nat.pow_le_pow_right (by omega) (by omega)))

theorem fee_bound (hq : 2 ≤ q) (hp : 2 ≤ p) : fee p q ≤ (q+1)^(31*p) := by
  have h := (short_powers hq hp).1
  have g : p*p+1 ≤ (q+1)^(2*p) := by
    rw [show 2*p=p+p by omega, Nat.pow_add]
    apply Nat.le_trans _ (Nat.mul_le_mul h h)
    rw [Nat.succ_mul,Nat.mul_succ]
    omega
  have width_bound : width p ≤ (q+1)^(3*p) := by
    rw [show 3*p=2*p+p by omega, Nat.pow_add]
    apply Nat.le_trans _ (Nat.mul_le_mul g h)
    have le := Nat.mul_le_mul_right p (show 4 ≤ p*p+1 by
      have := Nat.mul_le_mul hp hp
      omega)
    unfold width
    rw [Nat.mul_succ]
    omega
  unfold fee
  rw [show 31*p=25*p+2*p+(3*p+p) by omega, Nat.pow_add,Nat.pow_add,Nat.pow_add]
  exact Nat.mul_le_mul (Nat.le_trans (universe_size p q) (Nat.mul_le_mul_left _ g))
    (Nat.mul_le_mul width_bound (Nat.le_trans (Nat.le_succ _) h))

theorem slot_allowance (hq : 2 ≤ q) (hp : 2 ≤ p) :
    p ≤ (q+1)^(32*p) ∧ 2*p*fee p q ≤ (q+1)^(32*p) ∧
      overhead p q ≤ (q+1)^(32*p) := by
  obtain ⟨small,two,large⟩ := short_powers hq hp
  have bound := fee_bound hq hp
  have le : p ≤ (q+1)^p := by omega
  refine ⟨Nat.le_trans le (Nat.pow_le_pow_right (by omega) (by omega)),?_⟩
  rw [show 32*p=p+31*p by omega, Nat.pow_add]
  refine ⟨Nat.mul_le_mul two bound,?_⟩
  have h24 : 24*p*p ≤ (q+1)^(31*p) := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul large le) le)
    rw [← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _
    (show 2 ≤ (q+1)^p by omega))
  unfold overhead
  omega

theorem scaled_record (hq : 2 ≤ q) (hp : 2 ≤ p)
    (big : (q+1)^(64*p) ≤ D) (len : w.length ≤ D)
    (hw : ∀ a ∈ w, a < q) :
    ∃ N, Certificate w N ∧ p*N ≤ 18*D := by
  let M := (q+1)^(32*p)
  have pos : 0 < M := Nat.pow_pos (by omega)
  have fit : M*M ≤ D := by
    unfold M
    rw [← Nat.pow_add,show 32*p+32*p=64*p by omega]
    exact big
  have md : M ≤ D := Nat.le_trans (Nat.le_mul_of_pos_right _ pos) fit
  have size : w.length ≤ (D/M+1)*M := by
    rw [Nat.mul_comm]
    exact Nat.le_trans len (Nat.le_of_lt (Nat.lt_mul_div_succ _ pos))
  obtain ⟨N,cert,hN⟩ := finite_record hp (by omega : 0 < q) size hw
  obtain ⟨hm,hf,hb⟩ := slot_allowance hq hp
  change p ≤ M at hm
  change 2*p*fee p q ≤ M at hf
  change overhead p q ≤ M at hb
  have hi : p*(2*M*fee p q) ≤ D := by
    rw [show p*(2*M*fee p q)= M*(2*p*fee p q) by ac_rfl]
    exact Nat.le_trans (Nat.mul_le_mul_left M hf) fit
  have hc : (D/M+1)*overhead p q ≤ 2*D := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ hb)
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self D M
    omega
  exact ⟨N,cert,by omega⟩

/-- In real terminology one can take k = floor(log_q D).
This uniform form also covers the empty word for D positive. -/
theorem logarithmic_record (hq : 2 ≤ q) (order : q^k ≤ D)
    (len : w.length ≤ D) (hw : ∀ a ∈ w, a < q) :
    ∃ N, Certificate w N ∧ (k+1)*N ≤ 4608*D := by
  by_cases large : 256 ≤ k
  · let p := k/128
    have hp : 2 ≤ p := by unfold p; omega
    have big : (q+1)^(64*p) ≤ D := by
      have le : q+1 ≤ q^2 := by
        have := Nat.mul_le_mul_right q hq
        rw [Nat.pow_two]
        omega
      apply Nat.le_trans (Nat.pow_le_pow_left le _)
      rw [← Nat.pow_mul]
      exact Nat.le_trans (Nat.pow_le_pow_right (by omega)
        (by unfold p; omega)) order
    obtain ⟨N,cert,s⟩ := scaled_record hq hp big len hw
    refine ⟨N,cert,?_⟩
    apply Nat.le_trans (Nat.mul_le_mul_right N (by unfold p; omega : k+1 ≤ 256*p))
    rw [Nat.mul_assoc]
    omega
  · have pos := Nat.le_trans (Nat.one_le_pow k q (by omega)) order
    refine ⟨_,linear_record w,?_⟩
    apply Nat.le_trans (Nat.mul_le_mul_right _ (by omega : k+1 ≤ 256))
    omega

/-- Final input condition on the order of the matrices. -/
theorem record_in_order (hq : 2 ≤ q) (order : q^k ≤ n) (size : 4608*D ≤ (k+1)*n)
    (len : w.length ≤ D) (hw : ∀ a ∈ w, a < q) : Certificate w n := by
  by_cases big : n ≤ D
  · obtain ⟨N,cert,b⟩ := logarithmic_record hq (Nat.le_trans order big) len hw
    exact cert.weaken (Nat.le_of_mul_le_mul_left (Nat.le_trans b size) (by omega))
  · exact (linear_record w).weaken (by omega)

#print axioms linear_record
#print axioms scaled_record
#print axioms logarithmic_record
#print axioms record_in_order
end MatrixWords
