import SharedInteriors

/-! Join zones in groups. No name comparisons across distant groups
are needed, since a simultaneous jump makes every earlier tag too
old to match. The endpoint of a zone is always a private gate. -/
namespace MatrixWords.Binary

variable {p q R n t b r d : Nat} {s y w v u : Word} {clk : Clock}
  {bs cs : List Strip} {F : Stock} {L : List (Point Key)} {a : Strip}

structure Prepared (p q R : Nat) (clk : Clock) (r n : Nat) (s : Word)
    (t : Nat) (y : Word) (bs : List Strip) (w : Word) (L : List (Point Key)) : Prop where
  path : Chain (layout p R) (.own n s) bs (.own t y)
  live : ∀ a ∈ bs, Live (layout p R) clk r a
  distinct : (bs.map Part.dst).Nodup
  later : ∀ a ∈ bs, ∀ i z, a.dst = .own i z → n < i
  available : pool p q R clk ⊆ L
  covered : ∀ a ∈ bs, Internal (layout p R) L a
  word : printed bs = w

def PlanBound (p q R : Nat) (clk : Clock) (r n : Nat) (s w : Word) (d : Nat) : Prop :=
  ∃ t y bs L, Prepared p q R clk r n s t y bs w L ∧
    p*L.length + price p bs ≤ p*(pool p q R clk).length + 7*w.length + d

def zoneFee (p q : Nat) := 2*endFee p + base p q

def groupFee (p q R : Nat) := R*zoneFee p q + 2*R*base p q*jump p

theorem Day.different (day : Day p q R clk (fresh n) (.own n s) F u bs w)
    (rest : Prepared p q R (tick p F clk) r F.uid u t y cs v L)
    (ha : a ∈ bs) {b : Strip} (hb : b ∈ cs) : a.dst ≠ b.dst := by
  intro eq
  cases he : a.dst with
  | own i z =>
    have loc := day.locations a ha
    unfold Located at loc
    rw [he] at loc
    exact Nat.not_lt_of_ge loc.2 (rest.later _ hb _ _ (eq.symm.trans he))
  | link m z η =>
    have time := (day.path.all _ ha).finish _ _ _ he
    have low := (rest.live _ hb).finish _ _ _ (eq.symm.trans he)
    obtain ⟨W,j,rfl,_,_,active⟩ := (day.locations _ ha).batch he
    simp only [tick,if_pos active] at low
    omega

theorem Day.prepend (day : Day p q R clk (fresh n) (.own n s) F u bs w)
    (rest : Prepared p q R (tick p F clk) r F.uid u t y cs v L)
    (hp : 0 < p) (mb : load p q F ≤ 2*R) (slots : r+1 ≤ R) :
    Prepared p q R clk (r+1) n s t y (bs++cs) (w++v) L := by
  have lim : ∀ m, r+1 ≤ (layout p R m).R := by simpa only [layout_R] using
    (fun _ : Key => slots)
  have live := fun a ha => (rest.live a ha).tick (tick_step p F clk)
  have chain := day.path.join lim live (private_own _ _) rest.path
  have sub : pool p q R clk ⊆ L := List.Subset.trans
    (pool_mono _ _ _ (fun k => (tick_step p F clk k).1)) rest.available
  refine ⟨chain.1,chain.2,?_,?_,sub,?_,?_⟩
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨day.distinct,rest.distinct,?_⟩
    intro _ he _ hf
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hf
    exact day.different rest ha hb
  · intro a ha i z he
    rcases List.mem_append.mp ha with h|h
    · have loc := day.locations _ h
      unfold Located at loc
      rw [he] at loc
      exact loc.1
    · exact Nat.lt_of_le_of_lt day.move.uid (rest.later _ h _ _ he)
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact (day.cover hp mb h).raise sub
    · exact rest.covered _ h
  · simp only [printed,List.flatMap_append,← day.word,← rest.word]

theorem PlanBound.skip (rest : PlanBound p q R (leap p clk) R n s w d) :
    PlanBound p q R clk 0 n s w (d+2*R*base p q*jump p) := by
  obtain ⟨t,y,bs,L,h,paid⟩ := rest
  have step := leap_step p R clk
  have mono : ∀ m, clk m ≤ leap p clk m := fun m => by have := step m; omega
  refine ⟨t,y,bs,L,⟨h.path,fun _ ha => (h.live _ ha).jump step 0,
    h.distinct,h.later,List.Subset.trans (pool_mono _ _ _ mono) h.available,
    h.covered,h.word⟩,?_⟩
  have := pool_leap p q R clk
  omega

theorem PlanBound.first (hp : 2 ≤ p) (hq : 0 < q) (slots : r+1 ≤ R)
    (hw : ∀ a ∈ w, a < q) (sz : w.length ≤ R)
    (cont : ∀ F u, PlanBound p q R (tick p F clk) r F.uid u v d) :
    PlanBound p q R clk (r+1) n s (w++v) (zoneFee p q+d) := by
  obtain ⟨F,u,bs,day,mb,pb⟩ := one_zone hp hq hw R clk n s
  obtain ⟨t,y,cs,L,rest,cost⟩ := cont F u
  have pos : 0 < p := by omega
  refine ⟨t,y,_,L,day.prepend rest pos (by omega) slots,?_⟩
  rw [price_append,List.length_append,zoneFee]
  have := pool_paid pos q R F clk
  omega

theorem empty_bound (p q R : Nat) (clk : Clock) (n : Nat) (s : Word) :
    PlanBound p q R clk 0 n s [] 0 := by
  refine ⟨n,s,[],pool p q R clk,⟨.nil _,by simp,by simp,by simp,fun _ he => he,
    by simp,rfl⟩,?_⟩
  simp [price]

/-- r places in the current group, then b further groups of R zones. -/
theorem group_bound (hp : 2 ≤ p) (hq : 0 < q) (b r : Nat) (slots : r ≤ R)
    (hw : ∀ a ∈ w, a < q) (sz : w.length ≤ r*R + b*(R*R))
    (clk : Clock) (n : Nat) (s : Word) :
    PlanBound p q R clk r n s w (r*zoneFee p q + b*groupFee p q R) := by
  have step : ∀ b r, (∀ {w : Word}, r ≤ R → (∀ a ∈ w, a < q) →
      w.length ≤ r*R+b*(R*R) → ∀ clk n s, PlanBound p q R clk r n s w
        (r*zoneFee p q+b*groupFee p q R)) →
      ∀ {w : Word}, r+1 ≤ R → (∀ a ∈ w, a < q) →
      w.length ≤ (r+1)*R+b*(R*R) → ∀ clk n s, PlanBound p q R clk (r+1) n s w
        ((r+1)*zoneFee p q+b*groupFee p q R) := by
    intro b r back w slots hw sz clk n s
    have prev : (w.drop R).length ≤ r*R+b*(R*R) := by
      rw [List.length_drop]
      rw [Nat.succ_mul] at sz
      omega
    have sub : ∀ a ∈ w.drop R, a < q := fun _ ha => hw _ (List.mem_of_mem_drop ha)
    have h := PlanBound.first (clk:=clk) (n:=n) (s:=s) hp hq slots
      (w:=w.take R) (fun _ ha => hw _ (List.mem_of_mem_take ha)) (by rw [List.length_take]; exact Nat.min_le_left _ _)
      (fun F y => back (by omega) sub prev (tick p F clk) F.uid y)
    rw [List.take_append_drop] at h
    rw [Nat.succ_mul,show r*zoneFee p q + zoneFee p q + b*groupFee p q R =
      zoneFee p q + (r*zoneFee p q + b*groupFee p q R) by omega]
    exact h
  induction b generalizing r w clk n s with
  | zero =>
    induction r generalizing w clk n s with
    | zero =>
      simp at sz
      subst w
      simpa using empty_bound p q R clk n s
    | succ r ir => exact step 0 r ir slots hw sz clk n s
  | succ b ih =>
    induction r generalizing w clk n s with
    | zero =>
      have prev : w.length ≤ R*R + b*(R*R) := by
        rw [Nat.succ_mul] at sz
        omega
      have h := (ih R (Nat.le_refl _) hw prev (leap p clk) n s).skip
      rw [Nat.succ_mul,show 0*zoneFee p q + (b*groupFee p q R+groupFee p q R) =
        R*zoneFee p q + b*groupFee p q R + 2*R*base p q*jump p by unfold groupFee; omega]
      exact h
    | succ r ir => exact step (b+1) r ir slots hw sz clk n s

theorem Chain.gates {A : Type} {C : Layout A} {g h : Gate A} {bs : List (Part A)}
    (path : Chain C g bs h) :
    bs.map Part.src ++ [h] = g :: bs.map Part.dst := by
  induction path with
  | nil => rfl
  | cons _ _ _ ih => simp only [List.map_cons,List.cons_append,ih]

theorem Prepared.sources (ok : Prepared p q R clk r n s t y bs w L) :
    (bs.map Part.src).Nodup := by
  apply List.Nodup.sublist (List.sublist_append_left _ [Gate.own t y])
  rw [ok.path.gates]
  refine List.nodup_cons.mpr ⟨?_,ok.distinct⟩
  intro mem
  obtain ⟨a,ha,he⟩ := List.mem_map.mp mem
  exact Nat.lt_irrefl _ (ok.later _ ha _ _ he)

theorem groups_separate (hp : 2 ≤ p) (hq : 0 < q) (hw : ∀ a ∈ w, a < q)
    (sz : w.length ≤ b*(R*R))
    (budget : p+2*R*base p q*slack p R+7*w.length+b*groupFee p q R ≤ p*n) :
    Separates n w := by
  obtain ⟨t,y,bs,L,ok,paid⟩ := group_bound hp hq b 0 (Nat.zero_le R) hw
    (by simpa using sz) emptyClock 0 []
  have initial := pool_start p q R
  rw [← ok.word]
  apply charged_separation (p:=p) (by omega) ok.path ok.sources ok.distinct ok.covered
  rw [Nat.mul_add,Nat.mul_one]
  omega

#print axioms group_bound
#print axioms groups_separate
end MatrixWords.Binary
