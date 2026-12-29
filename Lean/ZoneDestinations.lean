import TaggedPatterns

/-! Within a zone we charge the destination of a piece when its cut
is chosen. Public destinations with the same name are distinguished
by their tags, private ones by a strictly increasing serial. -/
namespace MatrixWords.Binary

abbrev Strip := Part Key
abbrev Mark := Gate Key

variable {p q R i j z k r : Nat} {W η θ s w u : Word}
  {clk : Clock} {a b : Strip} {bs : List Strip} {g h : Mark} {S F T : Stock}

def book (S : Stock) : Mark → Stock
 | .own i w => consume S (.own i w)
 | .link n _ _ => consume S n

def Unused (p q : Nat) (S : Stock) (a : Strip) : Prop :=
  match a.dst with
  | .own i _ => i = S.uid + 1
  | .link (.own ..) _ _ => False
  | .link (.share W j) _ η =>
    W ∈ allPatterns p q ∧ a.body.length < W.length ∧
    j = S.cnt W / p ∧ η = variant p W (offset p W (S.cnt W)) ∧
    ∀ t, S.cnt W < t → S.cnt W / p = t/p →
      variant p W (offset p W t) < η

def Located (p q : Nat) (S F : Stock) (a : Strip) : Prop :=
  match a.dst with
  | .own i _ => S.uid < i ∧ i ≤ F.uid
  | .link (.own ..) _ _ => False
  | .link (.share W j) _ η =>
    W ∈ allPatterns p q ∧ a.body.length < W.length ∧
    ∃ t, S.cnt W ≤ t ∧ t < F.cnt W ∧ j = t/p ∧ η = variant p W (offset p W t)

theorem book_later (S : Stock) (g : Mark) : Later S (book S g) := by
  cases g with
  | own i u => exact after_consume S (.own i u)
  | link n z η => exact after_consume S n

theorem Located.lower (loc : Located p q T F a) (le : Later S T) :
    Located p q S F a := by
  unfold Located at *
  cases h : a.dst with
  | own i s =>
    rw [h] at loc
    exact ⟨Nat.lt_of_le_of_lt le.uid loc.1,loc.2⟩
  | link n z η =>
    cases n with
    | own => rw [h] at loc; contradiction
    | share W j =>
      rw [h] at loc
      obtain ⟨hw,sz,t,low,rest⟩ := loc
      exact ⟨hw,sz,t,Nat.le_trans (le.cnt W) low,rest⟩

theorem Unused.locate (new : Unused p q S a) (next : Later (book S a.dst) F) :
    Located p q S F a := by
  unfold Unused at new
  unfold Located
  cases h : a.dst with
  | own i s =>
    rw [h] at new next
    have hi : S.uid+1 ≤ F.uid := next.uid
    change i = S.uid+1 at new
    exact ⟨by omega,by omega⟩
  | link n z η =>
    cases n with
    | own => rw [h] at new; contradiction
    | share W j =>
      rw [h] at new next
      have later := next.cnt W
      simp only [book,consume,if_true] at later
      exact ⟨new.1,new.2.1,S.cnt W,Nat.le_refl _,later,new.2.2.1,new.2.2.2.1⟩

theorem Unused.separate (new : Unused p q S a) (loc : Located p q (book S a.dst) F b) :
    a.dst ≠ b.dst := by
  intro eq
  unfold Located at loc
  unfold Unused at new
  rw [← eq] at loc
  cases he : a.dst with
  | own i s =>
    rw [he] at new loc
    have lt : S.uid+1 < i := loc.1
    change i = S.uid+1 at new
    omega
  | link n z η =>
    cases n with
    | own => rw [he] at new; contradiction
    | share W j =>
      rw [he] at new loc
      obtain ⟨_,_,t,low,_,batch,tag⟩ := loc
      simp only [book,consume,if_true] at low
      have cmp := new.2.2.2.2 t low (new.2.2.1.symm.trans batch)
      exact List.lt_irrefl _ (tag ▸ cmp)

structure Day (p q R : Nat) (clk : Clock) (S : Stock) (g : Mark)
    (F : Stock) (s : Word) (bs : List Strip) (w : Word) : Prop where
  move : Later S F
  path : ZonePath (layout p R) clk g bs (.own F.uid s)
  locations : ∀ b ∈ bs, Located p q S F b
  distinct : (bs.map Part.dst).Nodup
  word : printed bs = w

theorem empty_day (p q R : Nat) (clk : Clock) (S : Stock) (s : Word) :
    Day p q R clk S (.own S.uid s) S s [] [] :=
  ⟨.refl _,.nil _,by simp,by simp,rfl⟩

theorem day_step (now : Today (layout p R) clk a) (new : Unused p q S a)
    (tail : Day p q R clk (book S a.dst) a.dst F s bs w) :
    Day p q R clk S a.src F s (a::bs) (a.word ++ w) := by
  have later := book_later S a.dst
  refine ⟨later.trans tail.move,.cons now tail.path,
    List.forall_mem_cons.mpr ⟨new.locate tail.move,fun b hb =>
      (tail.locations _ hb).lower later⟩,
    List.nodup_cons.mpr ⟨?_,tail.distinct⟩,?_⟩
  · intro bad
    obtain ⟨b,hb,h⟩ := List.mem_map.mp bad
    exact new.separate (tail.locations _ hb) h.symm
  · rw [← tail.word]
    exact List.flatMap_cons

def Admits (clk : Clock) (p : Nat) (g : Mark) (w : Word) :=
  OnTime clk g ∧ ∀ n z η, g = .link n z η → 3*p ≤ w.length ∧ w.take (3*p) = η

theorem admit_private (clk : Clock) (p i : Nat) (s w : Word) :
    Admits clk p (.own i s) w :=
  ⟨fun _ _ _ he => by contradiction,fun _ _ _ he => by contradiction⟩

theorem Admits.tag (h : Admits clk p a.src a.word) (R : Nat) :
    Tagged (layout p R) a := by
  intro n z η he
  rw [layout_f]
  exact h.2 n z η he

theorem admit_today (ready : Admits clk p a.src a.word)
    (ho : a.ok (layout p R)) (on_time : OnTime clk a.dst) :
    Today (layout p R) clk a := ⟨ho,ready.tag _,ready.1,on_time⟩

theorem day_private {d : Nat} {y : Word}
    (ready : Admits clk p g (d::y))
    (tail : Day p q R clk (consume S (.own (S.uid+1) y)) (.own (S.uid+1) y) F s bs w) :
    Day p q R clk S g F s (⟨g,.own (S.uid+1) y,d,y⟩::bs) ((d::y)++w) :=
  day_step (a:=⟨g,.own (S.uid+1) y,d,y⟩)
    (admit_today ready rfl (fun _ _ _ e => by contradiction)) rfl tail

#print axioms day_step
#print axioms day_private
end MatrixWords.Binary
