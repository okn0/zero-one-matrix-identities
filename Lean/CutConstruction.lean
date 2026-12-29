import ZoneLedger

/-! From movable offsets to blocks satisfying the chronological conditions. -/
namespace MatrixWords

variable {p q m l r c d k j : Nat} {S R F : Stock} {clk : Clock} {u v : Key}
  {f : Tape} {a : Piece} {bs : List Piece} {s w : Word}

def finalCut (n : Nat) (s : Word) : Cut := (.own n s,0)

structure Built (p q : Nat) (clk : Clock) (S : Stock) (u : Key)
    (F : Stock) (s : Word) (bs : List Piece) (w : Word) : Prop where
  bound : Bounds p q clk S F bs
  plan : Plan (atCut clk u) bs (finalCut F.uid s)
  entrance : Address p q S F u
  text : bs.flatMap Block.content = w

theorem built_end (p q : Nat) (clk : Clock) (S : Stock) (s : Word) :
    Built p q clk S (.own S.uid s) S s [] [] :=
  ⟨bounds_nil _ _ _ _, .nil _, ⟨Nat.le_refl _,Nat.le_refl _⟩,rfl⟩

def block (clk : Clock) (u v : Key) (letter : Nat) (y : Word)
    (ring : Word := []) (n : Nat := 0) : Piece :=
  ⟨atCut clk u, atCut clk v,letter,y,ring,n⟩

theorem build_step {letter n : Nat} {y t : Word}
    (head : Head p q S (block clk u v letter y t n))
    (mem : occurs (samples p v) y)
    (tail : Built p q clk (consume S u) v F s bs w) :
    Built p q clk S u F s (block clk u v letter y t n :: bs)
      ((copies t n ++ (letter::y)) ++ w) := by
  let b := block clk u v letter y t n
  have got := push (a:=b) head (clk:=clk) rfl rfl mem tail.entrance tail.bound tail.plan
  refine ⟨got.1,got.2,?_,?_⟩
  · cases u with
    | own i x =>
      change S.uid = i at head
      have hl : S.uid+1 ≤ F.uid := tail.bound.later.uid
      exact ⟨Nat.le_of_eq head,by omega⟩
    | share W j =>
      obtain ⟨hw,pos,hj,_⟩ := head
      have hl := tail.bound.later.cnt W
      simp only [consume,if_true] at hl
      have le := Nat.mul_div_le (S.cnt W) p
      refine ⟨hw,pos,?_⟩
      rw [hj,Nat.mul_comm]
      omega
  · rw [List.flatMap_cons,tail.text]
    rfl

def Available (p q : Nat) (S : Stock) (u : Key) (f : Tape) (c : Nat) : Prop :=
  match u with
  | .own n _ => S.uid = n
  | .share W j => W ∈ allPatterns p q ∧ 0 < W.length ∧ j = S.cnt W / p ∧
    clip f c (c+3*p) = variant p W (offset p W (S.cnt W)) ∧
    ∀ t, S.cnt W < t → S.cnt W / p = t/p →
      variant p W (offset p W t) < variant p W (offset p W (S.cnt W))

theorem available_head (clk : Clock) (v : Key) (av : Available p q S u f c)
    (space : c+3*p ≤ d) (lt : c < d) :
    Head p q S (block clk u v (f c) (clip f (c+1) d)) := by
  cases u with
  | own => exact av
  | share W j =>
    obtain ⟨hw,pos,hj,pre,order⟩ := av
    refine ⟨hw,pos,hj,rfl,?_,?_,order⟩
    · change 3*p ≤ (f c :: clip f (c+1) d).length
      simp; omega
    · change (f c :: clip f (c+1) d).take (3*p) = _
      rw [← clip_head lt,← pre]
      simpa only [Nat.add_sub_cancel_left] using
        clip_take f (show c ≤ c+3*p by omega) space

theorem build_first (av : Available p q S u f c)
    (space : c+3*p ≤ d) (lt : c < d)
    (mem : occurs (samples p v) (clip f (c+1) d))
    (tail : Built p q clk (consume S u) v F s bs w) :
    Built p q clk S u F s
      (block clk u v (f c) (clip f (c+1) d) :: bs) (clip f c d ++ w) := by
  have st := build_step (available_head clk v av space lt) mem tail
  rw [clip_head lt]
  exact st

theorem own_mem (p i : Nat) (x : Word) : occurs (samples p (.own i x)) x := by
  refine ⟨x,List.mem_cons_self,Nat.le_refl _,?_⟩
  simp [ending]

def massAllow (p q : Nat) (S : Stock) (u : Key) (l m : Nat) :=
  mass p q S + weight u + 2*(m-l)

def privateAllow (p l m : Nat) :=
  12*(m-l)+12*p*p+(if l = 0 then 12*p*p else 0)

def Reach (p q : Nat) (clk : Clock) (S : Stock) (u : Key) (f : Tape) (c l m : Nat) :=
  ∃ F s bs, Built p q clk S u F s bs (clip f c m) ∧
    mass p q F ≤ massAllow p q S u l m ∧
    p*cost bs ≤ privateAllow p l m

def Remaining (p m r : Nat) :=
  if r = m then 0 else 12*(m-r) + 12*p*p

def Close (p q : Nat) (clk : Clock) (R : Stock) (s : Word) (f : Tape) (r m : Nat) :=
  ∃ F y bs, Built p q clk R (.own R.uid s) F y bs (clip f r m) ∧
    mass p q F ≤ mass p q R + 2*(m-r) ∧
    p*cost bs ≤ Remaining p m r

def Reserved (p m l r : Nat) : Prop := l=0 ∨ r=m ∨ p*p < r-l

theorem private_cost {x y : Nat} (pick : Reserved p m l r) (lr : l ≤ r) (rm : r ≤ m)
    (small : x ≤ 12*p+y) (tail : p*y ≤ Remaining p m r) :
    p*x ≤ privateAllow p l m := by
  have h := Nat.mul_le_mul_left p small
  rw [Nat.mul_add, show p*(12*p) = 12*(p*p) by ac_rfl] at h
  simp only [Remaining,privateAllow,Nat.mul_assoc] at tail ⊢
  unfold Reserved at pick
  split at tail <;> split <;> omega

theorem reserve_mass (S : Stock) (u : Key) (p q : Nat) (lr : l ≤ r) (rm : r ≤ m)
    (tail : mass p q F ≤ mass p q (consume S u)+2*(m-r)) :
    mass p q F ≤ massAllow p q S u l m := by
  have := mass_step p q S u
  unfold massAllow
  omega

theorem private_short (hp : 2 ≤ p) (g : Gap f p m l r)
    (lc : l-p ≤ c) (cl : c ≤ l) (av : Available p q S u f c)
    (pick : Reserved p m l r) (short : r ≤ l+8*p)
    (cont : ∀ R y, Close p q clk R y f r m) :
    Reach p q clk S u f c l m := by
  have sep := g.sep
  have rm := g.last
  let R := consume S u
  let y := clip f (c+1) r
  let v := Key.own R.uid y
  obtain ⟨F,s,bs,built,mb,pb⟩ := cont R y
  have st := build_first (d:=r) av (by omega) (by omega) (own_mem p R.uid y) built
  rw [← clip_split f (by omega) rm] at st
  refine ⟨F,s,_,st,reserve_mass _ _ _ _ (by omega) rm mb,?_⟩
  apply private_cost pick (by omega) rm _ pb
  simp only [cost_cons,charge,block,atCut,Block.normal,List.length_nil,
    List.length_cons,clip_len]
  omega

theorem private_long (hp : 2 ≤ p) (g : Gap f p m l r)
    (lc : l-p ≤ c) (cl : c ≤ l) (av : Available p q S u f c)
    (pick : Reserved p m l r) (long : l+8*p < r)
    (cont : ∀ R y, Close p q clk R y f r m) :
    Reach p q clk S u f c l m := by
  have rm := g.last
  obtain ⟨b,d,n,t,hb,bd,dr,clen,room,vt,_,_,mid⟩ := split_gap g hp
  have dl : d < r := by omega
  let R := consume S u
  let x := clip f (c+1) b
  let y := clip f (d+1) r
  let v := Key.own R.uid x
  let R' := consume R v
  let v' := Key.own R'.uid y
  obtain ⟨F,s,bs,built,mb,pb⟩ := cont R' y
  have higher := build_step (u:=v) (v:=v') (letter:=f d) (S:=R) (t:=t) (n:=n)
    (show Head p q R (block clk v v' (f d) y t n) from rfl)
    (own_mem p R'.uid y) built
  have lab : f d :: y = clip f d r := (clip_head dl).symm
  rw [lab,← mid,← clip_split f bd dr,← clip_split f (Nat.le_trans bd dr) rm] at higher
  have lower := build_first (d:=b) av (by omega) (by omega)
    (own_mem p R.uid x) higher
  rw [← clip_split f (by omega) (by omega)] at lower
  refine ⟨F,s,_,lower,reserve_mass _ _ _ _ (by omega) rm mb,?_⟩
  apply private_cost pick (by omega) rm _ pb
  simp only [cost_cons,charge,block,atCut,Block.normal,List.length_nil,
    List.length_cons,clip_len,v,v',x,y]
  omega

theorem public_piece (hp : 2 ≤ p) (h : Bounded f q) (g : Gap f p m l r)
    (lc : l-p ≤ c) (cl : c ≤ l) (av : Available p q S u f c)
    (hl : p ≤ l) (short : r-l ≤ p*p) (hard : Hard f p r)
    (cont : ∀ R v d, r-p ≤ d → d ≤ r → Available p q R v f d → Reach p q clk R v f d r m) :
    Reach p q clk S u f c l m := by
  have sep := g.sep
  have rm := g.last
  have lr : l ≤ r := by omega
  have pos : 0 < p := by omega
  let W := pattern f p l r
  let R := consume S u
  let t := R.cnt W
  let v := Key.share W (t/p)
  let i := offset p W t
  have hi : i < p := offset_lt pos _ _
  have hw : W ∈ allPatterns p q := pattern_mem g hp h hl short
  have wl : W.length = r-l+4*p := pattern_len f hl lr
  have next : Available p q R v f (r-i) :=
    ⟨hw,by omega,rfl,(variant_eq f hl lr hi).symm,
      fun _ lt eq => offset_strict hl lr pos hard lt eq⟩
  obtain ⟨F,s,bs,tail,mb,pb⟩ := cont R v (r-i) (by omega) (by omega) next
  have mem : occurs (samples p v) (clip f (c+1) (r-i)) :=
    pattern_covers hl lr hi (by omega) (by omega)
  have st := build_first av (by omega) (by omega) mem tail
  rw [← clip_split f (by omega) (by omega)] at st
  refine ⟨F,s,_,st,?_,?_⟩
  · have step : mass p q R ≤ mass p q S + weight u := mass_step _ _ _ _
    have wt : weight v = W.length := rfl
    unfold massAllow at mb ⊢
    omega
  · have hn : r ≠ 0 := by omega
    simp only [privateAllow,hn,if_false] at pb
    simp only [cost_cons,charge,block,atCut,List.length_nil,v,Nat.zero_add,
      privateAllow]
    split <;> omega

theorem cut_zone (hp : 2 ≤ p) (h : Bounded f q) (space : l+4*p ≤ m)
    (edge : l = 0 ∨ p ≤ l) (lc : l-p ≤ c) (cl : c ≤ l)
    (av : Available p q S u f c) :
    Reach p q clk S u f c l m := by
  suffices H : ∀ n l c S u, m-l = n → l+4*p ≤ m → (l=0 ∨ p≤l) →
      l-p ≤ c → c ≤ l → Available p q S u f c → Reach p q clk S u f c l m by
    exact H (m-l) l c S u rfl space edge lc cl av
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l c S u hn space edge lc cl av
    obtain ⟨r,g⟩ := next_gap f hp space
    have sep := g.sep
    have rm := g.last
    have pr : p ≤ r := by omega
    have smaller : m-r < n := by omega
    by_cases pick : Reserved p m l r
    · have cont : ∀ R y, Close p q clk R y f r m := by
        intro R y
        by_cases endHere : r = m
        · subst r
          refine ⟨R,y,[],?_,by simp,by simp [Remaining,cost]⟩
          rw [clip_self]
          exact built_end _ _ _ _ _
        have room := (g.right.resolve_left endHere).1
        obtain ⟨F,s,bs,built,mb,pb⟩ :=
          ih (m-r) smaller r r R (.own R.uid y) rfl room (Or.inr pr) (by omega)
            (Nat.le_refl _) (show Available p q R (.own R.uid y) f r from rfl)
        refine ⟨F,s,bs,built,?_,?_⟩
        · simpa only [massAllow,weight,Nat.add_zero] using mb
        · have nz : r ≠ 0 := by omega
          simpa [Remaining,privateAllow,endHere,nz] using pb
      by_cases short : r ≤ l+8*p
      · exact private_short hp g lc cl av pick short cont
      · exact private_long hp g lc cl av pick (by omega) cont
    · unfold Reserved at pick
      have right := g.right.resolve_left (by omega)
      apply public_piece hp h g lc cl av (by omega) (by omega) right.2
      intro R v d low high next
      exact ih (m-r) smaller r d R v rfl right.1 (Or.inr pr) low high next

#print axioms cut_zone

end MatrixWords
