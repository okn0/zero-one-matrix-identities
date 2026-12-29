import ZoneDestinations

/-! Divide a word into pieces. Two endpoint charges pay for the two
short exceptional intervals. A long interval is paid for directly
from its length, even at an endpoint. All interior, short gaps use
the two tables and a fresh tag. -/
namespace MatrixWords.Binary

variable {p q R l c m r d : Nat} {g : Mark} {f : Tape} {clk : Clock}
  {S : Stock} {w s : Word}

def endFee (p : Nat) := 4*p*limit p + p
def reserve (p m l : Nat) :=
  (if l=0 then endFee p else 0) + (if l=m then 0 else endFee p)

def Reaches (p q R : Nat) (clk : Clock) (S : Stock)
    (g : Mark) (f : Tape) (c l m : Nat) : Prop :=
  ∃ F s bs, Day p q R clk S g F s bs (clip f c m) ∧
    load p q F ≤ load p q S + 2*(m-l) ∧
    price p bs ≤ 5*(m-c) + reserve p m l

def Entry (clk : Clock) (p : Nat) (g : Mark) (f : Tape) (c : Nat) :=
  OnTime clk g ∧ ∀ n z η, g = .link n z η → clip f c (c+3*p) = η

theorem own_entry (clk : Clock) (p i : Nat) (s : Word) (f : Tape) (c : Nat) :
    Entry clk p (.own i s) f c :=
  ⟨fun _ _ _ he => by contradiction,fun _ _ _ he => by contradiction⟩

theorem admit_cut (av : Entry clk p g f c) (lt : c < d) (room : c+3*p ≤ d) :
    Admits clk p g (f c :: clip f (c+1) d) := by
  rw [← clip_head lt]
  refine ⟨av.1,?_⟩
  intro n z η he
  refine ⟨by rw [clip_len]; omega,?_⟩
  have take := clip_take f (Nat.le_add_right c (3*p)) room
  rw [Nat.add_sub_cancel_left] at take
  exact take.trans (av.2 n z η he)

theorem own_fee (hp : 2 ≤ p) (gap : Gap f p m l r)
    (lc : l-p ≤ c) (cl : c ≤ l)
    (pick : l=0 ∨ r=m ∨ cutoff p < r-l) :
    p+toll p (clip f c r) + reserve p m r ≤ 5*(r-c) + reserve p m l := by
  have sep := gap.sep
  have rm := gap.last
  have ne : l ≠ m := by omega
  have nz : r ≠ 0 := by omega
  simp only [reserve,ne,nz,if_false,Nat.zero_add]
  by_cases big : cutoff p < r-l
  · have h := toll_long (long_cheap hp gap lc cl big)
    rw [clip_len] at h
    split <;> split <;> omega
  · have small : (clip f c r).length ≤ limit p := by rw [clip_len,limit]; omega
    have bound := Nat.le_trans (toll_short hp _) (Nat.mul_le_mul_left (4*p) small)
    have cost : p+toll p (clip f c r) ≤ endFee p := by unfold endFee; omega
    split <;> split <;> omega

theorem own_step (hp : 2 ≤ p) (gap : Gap f p m l r)
    (lc : l-p ≤ c) (cl : c ≤ l) (av : Entry clk p g f c)
    (pick : l=0 ∨ r=m ∨ cutoff p < r-l)
    (cont : ∀ T y, Reaches p q R clk T (.own T.uid y) f r r m) :
    Reaches p q R clk S g f c l m := by
  have sep := gap.sep
  have rm := gap.last
  have cr : c < r := by omega
  let y := clip f (c+1) r
  let T := consume S (.own (S.uid+1) y)
  obtain ⟨F,s,bs,tail,mb,pb⟩ := cont T y
  have all := day_private (S:=S) (admit_cut av cr (by omega)) tail
  rw [← clip_head cr,← clip_split f (by omega) rm] at all
  refine ⟨F,s,_,all,?_,?_⟩
  · have eq : load p q T = load p q S := rfl
    omega
  · simp only [price_cons,fee,Part.word,← clip_head cr]
    have bound := own_fee hp gap lc cl pick
    omega

theorem link_step (hp : 2 ≤ p) (h : Bounded f q) (gap : Gap f p m l r)
    (lc : l-p ≤ c) (cl : c ≤ l) (av : Entry clk p g f c)
    (hl : p ≤ l) (short : r-l ≤ cutoff p) (hard : Hard f p r)
    (cont : ∀ T v d, r-p ≤ d → d ≤ r → Entry clk p v f d →
      Reaches p q R clk T v f d r m) :
    Reaches p q R clk S g f c l m := by
  have sep := gap.sep
  have rm := gap.last
  have lr : l ≤ r := by omega
  have pos : 0 < p := by omega
  let W := pattern f p l r
  let t := S.cnt W
  let n := Key.share W (t/p)
  let i := offset p W t
  let η := optionWord f p r i
  let v := Gate.link n (clk n) η
  let a : Strip := ⟨g,v,f c,clip f (c+1) (r-i)⟩
  have hi : i < p := offset_lt pos _ _
  have lt : c < r-i := by omega
  have hw : W ∈ allPatterns p q := pattern_mem gap hp h hl short
  have wl : W.length = r-l+4*p := pattern_len f hl lr
  have tag : η = variant p W (offset p W (S.cnt W)) := (variant_eq f hl lr hi).symm
  have next : Entry clk p v f (r-i) := by
    unfold v
    constructor <;> intro _ _ _ he <;> cases he <;> rfl
  have ok : a.ok (layout p R) :=
    valid_cut f R hl sep short hi (by omega : l-p ≤ c+1) (by omega)
  have now : Today (layout p R) clk a :=
    admit_today (admit_cut av lt (by omega)) ok next.1
  have new : Unused p q S a := by
    refine ⟨hw,?_,rfl,tag,?_⟩
    · change (clip f (c+1) (r-i)).length < W.length
      rw [clip_len]; omega
    · intro j hj he
      change variant p W (offset p W j) < η
      rw [tag]
      exact offset_strict hl lr pos hard hj he
  obtain ⟨F,s,bs,tail,mb,pb⟩ := cont (consume S n) v (r-i) (by omega) (by omega) next
  have all := day_step now new tail
  have cut : a.word = clip f c (r-i) := (clip_head lt).symm
  rw [cut,← clip_split f (by omega) (by omega)] at all
  refine ⟨F,s,_,all,?_,?_⟩
  · have step : load p q (consume S n) ≤ load p q S + W.length := load_next _ _ _ _ _
    omega
  · have pay : fee p a = p := rfl
    have nz : r ≠ 0 := by omega
    have ne : l ≠ m := by omega
    simp only [price_cons,pay,reserve,nz,ne,if_false] at pb ⊢
    split at pb <;> split <;> omega

theorem cut_day (hp : 2 ≤ p) (h : Bounded f q) (space : l+4*p ≤ m)
    (edge : l = 0 ∨ p ≤ l) (lc : l-p ≤ c) (cl : c ≤ l)
    (av : Entry clk p g f c) :
    Reaches p q R clk S g f c l m := by
  suffices H : ∀ d l c S v, m-l = d → l+4*p ≤ m → (l=0 ∨ p≤l) →
      l-p ≤ c → c ≤ l → Entry clk p v f c → Reaches p q R clk S v f c l m by
    exact H (m-l) l c S g rfl space edge lc cl av
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro l c S v hd space edge lc cl av
    obtain ⟨r,gap⟩ := next_gap f hp space
    have sep := gap.sep
    have rm := gap.last
    have pr : p ≤ r := by omega
    have small : m-r < d := by omega
    by_cases pick : l=0 ∨ r=m ∨ cutoff p < r-l
    · apply own_step hp gap lc cl av pick
      intro T y
      by_cases stop : r=m
      · subst r
        refine ⟨T,y,[],?_,by simp,by simp [price]⟩
        rw [clip_self]
        exact empty_day _ _ _ _ _ _
      have room := (gap.right.resolve_left stop).1
      exact ih (m-r) small r r T (.own T.uid y) rfl room (Or.inr pr) (by omega)
        (Nat.le_refl _) (own_entry _ _ _ _ _ _)
    · have right := gap.right.resolve_left (by omega)
      apply link_step hp h gap lc cl av (by omega) (by omega) right.2
      intro T u b low high he
      exact ih (m-r) small r b T u rfl right.1 (Or.inr pr) low high he

theorem limit_ge (hp : 2 ≤ p) : 4*p ≤ limit p := by
  have h := Nat.pow_le_pow_right (show 0 < p by omega) (show 1 ≤ 5 by omega)
  rw [Nat.pow_one] at h
  unfold limit cutoff
  omega

theorem one_zone (hp : 2 ≤ p) (hq : 0 < q) (hw : ∀ a ∈ w, a < q)
    (R : Nat) (clk : Clock) (n : Nat) (s : Word) :
    ∃ F y bs, Day p q R clk (fresh n) (.own n s) F y bs w ∧
      load p q F ≤ 2*w.length ∧ price p bs ≤ 5*w.length + 2*endFee p := by
  by_cases big : 4*p ≤ w.length
  · have h := tape_bdd hq hw
    obtain ⟨F,y,bs,plan,mb,pb⟩ := cut_day (S:=fresh n) (R:=R) hp h
      (show 0+4*p ≤ w.length by omega) (Or.inl rfl) (by omega)
      (Nat.le_refl 0) (own_entry clk p n s _ _)
    rw [tape_clip] at plan
    have ne : 0 ≠ w.length := by omega
    simp only [reserve,ne,if_false,if_true,fresh_load,Nat.sub_zero] at mb pb
    exact ⟨F,y,bs,plan,by omega,by omega⟩
  cases w with
  | nil =>
    exact ⟨fresh n,s,[],empty_day _ _ _ _ _ _,by simp,by simp [price]⟩
  | cons a u =>
    let T := consume (fresh n) (.own (n+1) u)
    have plan := day_private (S:=fresh n) (admit_private clk p n s (a::u))
      (empty_day p q R clk T u)
    rw [List.append_nil] at plan
    refine ⟨T,u,_,plan,?_,?_⟩
    · have eq : load p q T = load p q (fresh n) := rfl
      rw [eq,fresh_load]
      omega
    · have small : (a::u).length ≤ limit p := Nat.le_trans (by omega) (limit_ge hp)
      have bound := Nat.le_trans (toll_short hp _) (Nat.mul_le_mul_left (4*p) small)
      simp only [price,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fee,
        Part.word,endFee]
      omega

#print axioms cut_day
#print axioms one_zone
end MatrixWords.Binary
