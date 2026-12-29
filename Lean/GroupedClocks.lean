import GateExtremality

/-!
Local conditions on an entire zone suffice for the comparison lemmas.
A small ordinary tick and a simultaneous jump are handled separately.
The allowance r measures how many ordinary ticks a future zone in this
group can cost. This avoids comparing numbers of active zones of two
different names.
-/
namespace MatrixWords.Binary

abbrev Dial (A : Type) := A → Nat
variable {A : Type} {C : Layout A} {clk next : Dial A} {n m : A} {y z c d i j t r : Nat}
  {η θ u v : Word} {s a b : Part A} {bs cs : List (Part A)} {g h k : Gate A}

def Private (g : Gate A) := ∀ n z η, g ≠ .link n z η

theorem private_own (i : Nat) (w : Word) : Private (A:=A) (.own i w) :=
  fun _ _ _ => by simp

def Tagged (C : Layout A) (a : Part A) :=
  ∀ n c θ, a.src = .link n c θ →
    (C n).f ≤ a.word.length ∧ a.word.take (C n).f = θ

def OnTime (clk : Dial A) (g : Gate A) :=
  ∀ n z η, g = .link n z η → z = clk n

structure Today (C : Layout A) (clk : Dial A) (a : Part A) : Prop where
  ok : a.ok C
  tagged : Tagged C a
  start : OnTime clk a.src
  finish : OnTime clk a.dst

structure Live (C : Layout A) (clk : Dial A) (r : Nat) (a : Part A) : Prop where
  tagged : Tagged C a
  start : ∀ n z η, a.src = .link n z η → clk n ≤ z
  finish : ∀ n z η, a.dst = .link n z η → clk n ≤ z
  switch : ∀ n z η, a.src = .link n z η → z ≤ clk n + (C n).penalty →
    ∀ m c θ, a.dst = .link m c θ → c ≤ clk m + r

theorem Today.live (h : Today C clk a) (r : Nat) : Live C clk r a := by
  refine ⟨h.tagged,fun _ _ _ he => Nat.le_of_eq (h.start _ _ _ he).symm,
    fun _ _ _ he => Nat.le_of_eq (h.finish _ _ _ he).symm,?_⟩
  intro _ _ _ _ _ m c θ he
  rw [h.finish _ _ _ he]
  omega

theorem Live.tick (h : Live C next r a)
    (step : ∀ n, clk n ≤ next n ∧ next n ≤ clk n + 1) :
    Live C clk (r+1) a := by
  refine ⟨h.tagged,fun n _ _ he => Nat.le_trans (step n).1 (h.start _ _ _ he),
    fun n _ _ he => Nat.le_trans (step n).1 (h.finish _ _ _ he),?_⟩
  intro n z η src near m c θ dst
  have close := h.switch n z η src (by have := step n; omega) m c θ dst
  have := step m
  omega

theorem Live.jump (h : Live C next d a)
    (step : ∀ n, clk n + (C n).penalty < next n) (r : Nat) : Live C clk r a := by
  refine ⟨h.tagged,?_,?_,?_⟩
  · intro n z η he
    have := step n
    have := h.start _ _ _ he
    omega
  · intro n z η he
    have := step n
    have := h.finish _ _ _ he
    omega
  · intro n z η he
    have := step n
    have := h.start _ _ _ he
    omega

theorem chronological (here : Today C clk a) (limit : ∀ m, r ≤ (C m).R)
    (future : ∀ b ∈ bs, Live C clk r b)
    (ending : Private g) (tail : Chain C a.dst bs g) : Ready C a bs g := by
  intro n z η dst
  have eq := here.finish n z η dst
  subst z
  have all := List.forall_mem_cons.mpr ⟨here.live r,future⟩
  have low (m : A) : Low (a::bs) m (clk m) 0 :=
    fun b hb c θ he => (all _ hb).finish m c θ he
  have first : (C n).f ≤ (printed bs).length ∧ (printed bs).take (C n).f = η := by
    generalize h : a.dst = s at tail dst
    cases tail with
    | nil => exact False.elim (ending _ _ _ dst)
    | @cons b bs g _ _ _ =>
      obtain ⟨len,tag⟩ := (future b List.mem_cons_self).tagged _ _ _ dst
      change (C n).f ≤ (b.word ++ printed bs).length ∧
        (b.word ++ printed bs).take (C n).f = η
      rw [List.take_append_of_le_length len,List.length_append]
      exact ⟨by omega,tag⟩
  refine ⟨low _,first.1,first.2,?_⟩
  intro b hb c θ _ _ hi _
  refine ⟨Ne.symm (ending _ _ _),?_⟩
  intro v hv src
  obtain ⟨len,tag⟩ := (all v hv).tagged _ _ _ src
  refine ⟨len,tag,?_⟩
  intro m d φ he w hw t τ h
  have l := (all v hv).switch n c θ src hi m d φ he
  have e := (all w hw).finish m t τ h
  have := limit m
  omega

inductive ZonePath (C : Layout A) (clk : Dial A) :
    Gate A → List (Part A) → Gate A → Prop
  | nil (g : Gate A) : ZonePath C clk g [] g
  | cons {a : Part A} {bs : List (Part A)} {g : Gate A}
      (now : Today C clk a) (tail : ZonePath C clk a.dst bs g) :
      ZonePath C clk a.src (a::bs) g

theorem ZonePath.all (run : ZonePath C clk g bs h) : ∀ a ∈ bs, Today C clk a := by
  induction run with
  | nil => simp
  | cons now _ ih => exact List.forall_mem_cons.mpr ⟨now,ih⟩

theorem ZonePath.join (run : ZonePath C clk g bs h)
    (limit : ∀ m, r ≤ (C m).R) (future : ∀ b ∈ cs, Live C clk r b)
    (ending : Private k) (tail : Chain C h cs k) :
    Chain C g (bs++cs) k ∧ ∀ b ∈ bs++cs, Live C clk r b := by
  induction run with
  | nil => exact ⟨tail,future⟩
  | cons now _ ih =>
    obtain ⟨later,all⟩ := ih tail
    exact ⟨.cons now.ok (chronological now limit all ending later) later,
      List.forall_mem_cons.mpr ⟨now.live r,all⟩⟩

#print axioms ZonePath.join
#print axioms Live.tick
#print axioms Live.jump
end MatrixWords.Binary
