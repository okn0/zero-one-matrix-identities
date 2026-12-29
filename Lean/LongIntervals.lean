import BinarySeparation

/-!
A long non-anchor interval supplies a cheap device. We use the
rectangular version of the period formula with N+1=p^2 and
H=floor(m/p^2)+1. This keeps all cost estimates integral.
-/
namespace MatrixWords.Binary

def cutoff (p : Nat) := 32*p^5
def limit (p : Nat) := cutoff p + p

def Cheap (p : Nat) (w : Word) :=
  ∃ D : Device, D.original = w ∧ D.Selects ∧ (∀ a, D.Builds a) ∧
    p*D.budget ≤ 4*w.length

variable {p m L l r c d h b n j : Nat} {f : Tape} {u B v : Word}

theorem rectangles (hp : 2 ≤ p) (many : p^4 ≤ m) :
    ∃ H N, 0 < H ∧ m < H*(N+1) ∧ p*p*(H+N) ≤ 2*m := by
  have pos : 0 < p*p := Nat.mul_pos (by omega) (by omega)
  refine ⟨m/(p*p)+1,p*p-1,Nat.succ_pos _,?_,?_⟩
  · rw [Nat.sub_add_cancel pos,Nat.mul_comm]
    exact Nat.lt_mul_div_succ m pos
  · have bound := Nat.mul_div_le m (p*p)
    rw [show m/(p*p)+1+(p*p-1)=m/(p*p)+p*p by omega,Nat.mul_add]
    rw [show p^4 = p*p*(p*p) by rw [show 4=2+2 by decide,Nat.pow_add,Nat.pow_two]] at many
    omega

theorem cheap_loop (hp : 2 ≤ p) (hu : 2 ≤ u.length) (hb : 0 < B.length)
    (hv : 2 ≤ v.length) (many : p^4 ≤ m)
    (wide : u.length+v.length+m*B.length < p*(u.length+v.length))
    (small : p*(u.length+v.length) ≤ 2*(u.length+v.length+m*B.length)) :
    Cheap p (passage u B v m) := by
  obtain ⟨H,N,pos,width,cap⟩ := rectangles hp many
  refine ⟨Device.cycles u B v m p (H+N) (by omega) hb,rfl,
      Device.cycles_selects _ hb pos width wide,fun a => Device.cycles_builds a _ _ _ hu hb hv,?_⟩
  have wheels : p*(p*((H+N)*B.length)) ≤ 2*(m*B.length) := by
    rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ cap
  simp only [Device.cycles,passage,List.length_append,copies_size]
  rw [Nat.mul_add p (u.length+v.length)]
  omega

theorem bounds_long (hp : 2 ≤ p) (gt : cutoff p < L) :
    12*(p*p) ≤ L ∧ L/p+1+11*p ≤ L ∧ p^5 ≤ L := by
  have ge := Nat.pow_le_pow_right (show 0 < p by omega) (show 2 ≤ 5 by decide)
  rw [Nat.pow_two] at ge
  have sq := Nat.le_mul_of_pos_left p (show 0 < p by omega)
  have half := Nat.le_trans (Nat.mul_le_mul_right (L/p) hp) (Nat.mul_div_le L p)
  unfold cutoff at gt
  omega

theorem long_profile (hp : 2 ≤ p) (gt : cutoff p < L)
    (low : L/p+1 ≤ j) (high : j ≤ L/p+1+10*p)
    (mid : j+m*h=L) (small : h ≤ p) :
    L < p*j ∧ p*j ≤ 2*L ∧ p^4 ≤ m := by
  obtain ⟨a,_,_⟩ := bounds_long hp gt
  have pay := Nat.le_trans (Nat.lt_mul_div_succ L (show 0 < p by omega))
    (Nat.mul_le_mul_left p low)
  have tight : p*j ≤ 2*L := by
    have bound := Nat.mul_le_mul_left p (show j ≤ L/p+12*p by omega)
    have eq : p*(12*p)=12*(p*p) := by ac_rfl
    rw [Nat.mul_add,eq] at bound
    have := Nat.mul_div_le L p
    omega
  refine ⟨pay,tight,?_⟩
  have half := Nat.le_trans (Nat.mul_le_mul_right (L/p) hp) (Nat.mul_div_le L p)
  have sq := Nat.le_mul_of_pos_left p (show 0 < p by omega)
  have ge := Nat.pow_le_pow_right (show 0 < p by omega) (show 2 ≤ 5 by decide)
  rw [Nat.pow_two] at ge
  have mh := Nat.mul_le_mul_left m small
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p by omega)
  rw [← Nat.pow_succ,show (4:Nat).succ=5 by rfl]
  unfold cutoff at gt
  omega

/-- The start c may have slid to the left of the preceding anchor l.
The right offset is zero for a long private piece. -/
theorem long_cheap (hp : 2 ≤ p) (gap : Gap f p n l r)
    (lc : l-p ≤ c) (cl : c ≤ l) (long : cutoff p < r-l) :
    Cheap p (clip f c r) := by
  let L := r-c
  have gt : cutoff p < L := by unfold L; omega
  have room := (bounds_long hp gt).2.1
  have nz := Nat.zero_le (L/p)
  obtain ⟨h,pos,hi,per⟩ := gap.period
  let b := l+4*p+(L/p+1)
  let d := r-4*p-b
  let m := d/h
  let t := b+m*h
  have wide : b+4*p ≤ r := by unfold b; unfold L at *; omega
  have pay : m*h+d%h=d := by rw [Nat.mul_comm]; exact Nat.div_add_mod d h
  have extra := Nat.mod_lt d pos
  have end1 : t+4*p ≤ r := by unfold t; unfold d at *; omega
  have end2 : r ≤ t+5*p := by unfold t; unfold d at *; omega
  have cb : c+2 ≤ b := by unfold b; have := Nat.zero_le (L/p); omega
  have bt : b ≤ t := by unfold t; omega
  let U := clip f c b
  let B := clip f b (b+h)
  let V := clip f t r
  have ulen : U.length = b-c := clip_len _ _ _
  have vlen : V.length = r-t := clip_len _ _ _
  have blen : B.length = h := by simp [B]
  have mid : U.length+V.length+m*B.length=L := by
    rw [blen]
    unfold L t at *
    omega
  obtain ⟨left,right,many⟩ := long_profile hp gt
    (show L/p+1 ≤ U.length+V.length by unfold b at *; omega)
    (by unfold b at *; omega) mid (by omega)
  have per' : Period f b (r-4*p) h := fun i lb ub =>
    per i (Nat.le_trans (Nat.le_add_right _ _) lb) ub
  have rep : clip f b t = copies B m := period_blocks per' (by change t ≤ _; omega)
  have eq : clip f c r = passage U B V m := by
    rw [passage,← rep,clip_split f (show c ≤ t by omega) (by omega : t ≤ r),
      clip_split f (by omega : c ≤ b) bt]
  rw [eq]
  exact cheap_loop hp (by omega) (by omega) (by omega) many
    (by rw [mid]; exact left) (by rw [mid]; exact right)

#print axioms cheap_loop
#print axioms long_cheap
end MatrixWords.Binary
