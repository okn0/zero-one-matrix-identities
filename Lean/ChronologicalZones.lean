import CutConstruction

/-! Consecutive zones and allocation of the local zone numbers. -/
namespace MatrixWords
variable {p q n M : Nat} {clk : Clock} {F : Stock} {s w : Word}
  {a b : Piece} {bs cs : List Piece} {x y z : Cut}

structure Separated (a b : Piece) : Prop where
  src : b.src ≠ a.src
  dst : b.dst ≠ a.src
  order : b.dst.1 = a.dst.1 → a.dst.2 ≤ b.dst.2

theorem Plan.splice (h : Plan x bs y) (g : Plan y cs z)
    (ok : ∀ a ∈ bs, ∀ b ∈ cs, Separated a b) : Plan x (bs++cs) z := by
  induction h with
  | nil => exact g
  | @cons a l r cond tail ih =>
    have all := ok a List.mem_cons_self
    rw [List.cons_append]
    refine .cons ?_ (ih g (fun b hb => ok b (List.mem_cons_of_mem _ hb)))
    constructor
    · intro b hb hs
      rcases List.mem_append.mp hb with hb | hb
      · exact cond.order b hb hs
      · exact False.elim ((all b hb).src hs)
    · intro b hb hs c hc hk
      rw [← List.cons_append] at hb hc
      rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hc with hc | hc
        · exact cond.time b hb hs c hc hk
        · exact (ok b hb c hc).order hk
      · exact False.elim ((all b hb).src hs)
    · exact cond.first
    · intro ha b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact cond.isolated ha b hb
      · exact ⟨(all b hb).src,(all b hb).dst⟩

/-- A clock step reserves one new integer for each batch used in this zone. -/
def tick (p : Nat) (F : Stock) (clk : Clock) : Clock
  | .own _ _ => 0
  | k@(.share W j) => clk k + if j*p < F.cnt W then 1 else 0

def Future (clk : Clock) (i : Nat) (x : Cut) : Prop :=
  match x.1 with
  | .own j _ => i ≤ j ∧ x.2 = 0
  | .share W k => clk (.share W k) ≤ x.2

def Passed (clk : Clock) (i : Nat) (x : Cut) : Prop :=
  match x.1 with
  | .own j _ => j < i ∧ x.2 = 0
  | .share W k => x.2 < clk (.share W k)

def StartsAfter (clk : Clock) (i : Nat) (bs : List Piece) : Prop :=
  ∀ a ∈ bs, Future clk i a.src ∧ Future clk i a.dst

theorem Future.not_passed (h : Future clk n x) (g : Passed clk n y) : x ≠ y := by
  intro e
  subst y
  unfold Future at h
  unfold Passed at g
  cases f : x.1 <;> simp only [f] at h g <;> omega

theorem Future.prev (h : Future (tick p F clk) F.uid x) (hi : n ≤ F.uid) :
    Future clk n x := by
  unfold Future at *
  cases e : x.1 <;> simp only [e,tick] at h <;> omega

theorem future_now {u : Key}
    (h : Address p q (fresh n) F u) : Future clk n (atCut clk u) := by
  cases u with
  | own => exact ⟨h.1,rfl⟩
  | share => exact Nat.le_refl _

theorem Origin.address (o : Origin p q (fresh n) F a) : Address p q (fresh n) F a.src.1 := by
  unfold Origin at o
  unfold Address
  cases e : a.src.1 with
  | own =>
    rw [e] at o
    exact ⟨o.1,Nat.le_of_lt o.2⟩
  | share W j =>
    rw [e] at o
    obtain ⟨hW,hp,_,t,_,ht,hj,_⟩ := o
    refine ⟨hW,hp,?_⟩
    rw [hj,Nat.mul_comm]
    exact Nat.lt_of_le_of_lt (Nat.mul_div_le t p) ht

theorem Bounds.now (h : Bounds p q clk (fresh n) F bs) : StartsAfter clk n bs := by
  intro a ha
  obtain ⟨hs,os⟩ := h.starts a ha
  obtain ⟨hd,od⟩ := h.ends a ha
  exact ⟨hs.symm ▸ future_now (clk:=clk) os.address,hd.symm ▸ future_now (clk:=clk) od⟩

theorem Bounds.past (h : Bounds p q clk (fresh n) F bs) (ha : a ∈ bs) :
    Passed (tick p F clk) F.uid a.src := by
  obtain ⟨hs,os⟩ := h.starts a ha
  have ad := os.address
  have snd : a.src.2 = clockAt clk a.src.1 := congrArg Prod.snd hs
  unfold Passed
  unfold Address at ad
  unfold Origin at os
  cases e : a.src.1 with
  | own j w =>
    rw [e] at os snd
    exact ⟨os.2,snd⟩
  | share W j =>
    simp only [e,clockAt] at snd
    rw [e] at ad
    simp [tick,ad.2.2,snd]

theorem Bounds.next (h : Bounds p q clk (fresh n) F bs)
    (hx : StartsAfter (tick p F clk) F.uid cs) :
    ∀ a ∈ bs, ∀ b ∈ cs, Separated a b := by
  intro a ha b hb
  have pa := h.past ha
  obtain ⟨s,d⟩ := hx b hb
  refine ⟨s.not_passed pa,d.not_passed pa,?_⟩
  intro eq
  have hd := (h.ends a ha).1
  have snd : a.dst.2 = clockAt clk a.dst.1 := congrArg Prod.snd hd
  unfold Future at d
  rw [eq] at d
  cases e : a.dst.1 <;> simp only [e,tick,clockAt] at snd d <;> omega

structure Zone (p q : Nat) (clk : Clock) (n : Nat) (s w : Word)
    (F : Stock) (y : Word) (bs : List Piece) : Prop where
  built : Built p q clk (fresh n) (.own n s) F y bs w
  massBound : mass p q F ≤ 2*w.length
  fee : p*cost bs ≤ 12*w.length + 24*p*p

theorem zone_short (q : Nat) (clk : Clock) (n : Nat) (s : Word)
    (h : w.length < 4*p) : ∃ F y bs, Zone p q clk n s w F y bs := by
  cases w with
  | nil =>
    exact ⟨fresh n,s,[],built_end _ _ _ _ _,by simp,by simp [cost]⟩
  | cons a w =>
    let u := Key.own n s
    let v := Key.own (n+1) w
    let F := consume (fresh n) u
    have step := build_step (S:=fresh n) (u:=u) (v:=v)
      (show Head p q (fresh n) (block clk u v a w) from rfl)
      (own_mem p (n+1) w) (built_end p q clk F w)
    rw [List.append_nil] at step
    refine ⟨F,w,_,step,?_,?_⟩
    · exact Nat.le_trans (mass_step p q (fresh n) u) (by simp [weight,u])
    · have bound := Nat.mul_le_mul_left p (Nat.le_of_lt h)
      rw [show p*(4*p)=4*(p*p) by ac_rfl] at bound
      simp only [cost_cons,charge,block,atCut,v,Block.normal,List.length_nil,
        List.length_cons,Nat.zero_add, Nat.mul_assoc] at *
      simp only [cost,List.map_nil,List.sum_nil,Nat.add_zero]
      omega

theorem zone_exists (clk : Clock) (n : Nat) (s : Word)
    (hp : 2 ≤ p) (hq : 0 < q) (hw : ∀ x ∈ w, x < q) :
    ∃ F y bs, Zone p q clk n s w F y bs := by
  by_cases h : w.length < 4*p
  · exact zone_short q clk n s h
  obtain ⟨F,y,bs,built,mb,fee⟩ :=
    cut_zone (clk:=clk) (l:=0) (m:=w.length) (c:=0)
      (S:=fresh n) (u:=.own n s) hp (tape_bdd hq hw)
      (by omega) (Or.inl rfl) (by omega) (Nat.le_refl _) (by rfl)
  rw [tape_clip] at built
  refine ⟨F,y,bs,built,?_,?_⟩
  · simpa [massAllow,weight] using mb
  · simp only [privateAllow,if_true,Nat.sub_zero,Nat.mul_assoc] at mb fee ⊢
    omega

#print axioms zone_exists
#print axioms Plan.splice
#print axioms Bounds.next
end MatrixWords
