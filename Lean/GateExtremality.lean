import ReadGates

/-!
Global extremality from chronological, local conditions. In particular
there is no hypothesis on the spelling of any competing walk.
-/
namespace MatrixWords.Binary
open Point
variable {A : Type} {C : Layout A} {n m : A} {y z c d i j t r : Nat}
  {η θ u v : Word} {e : Edge (Point A)} {es fs : Arrows A}
  {s a b : Part A} {bs : List (Part A)} {g h : Gate A}

/-- Conditions at the beginning of any remaining chronological list.
The bound at an alternative gate only concerns a successor in the
same clock group. -/
def Ready (C : Layout A) (a : Part A) (bs : List (Part A)) (g : Gate A) :=
  ∀ n z η, a.dst = .link n z η →
    Low (a::bs) n z 0 ∧ (C n).f ≤ (printed bs).length ∧
      (printed bs).take (C n).f = η ∧
    ∀ b ∈ a::bs, ∀ c θ, b.dst = .link n c θ →
      z ≤ c → c ≤ z+(C n).penalty → θ < η →
      Gate.link n c θ ≠ g ∧
      ∀ v ∈ a::bs, v.src = .link n c θ →
        (C n).f ≤ v.word.length ∧ v.word.take (C n).f = θ ∧ NotEarly C (a::bs) v

inductive Chain (C : Layout A) : Gate A → List (Part A) → Gate A → Prop
  | nil (g : Gate A) : Chain C g [] g
  | cons {a : Part A} {bs : List (Part A)} {g : Gate A}
      (ok : a.ok C) (start : Ready C a bs g)
      (tail : Chain C a.dst bs g) : Chain C a.src (a::bs) g

theorem Chain.all (chain : Chain C g bs h) : ∀ a ∈ bs, a.ok C := by
  induction chain with
  | nil => simp
  | cons ok _ _ ih => exact List.forall_mem_cons.mpr ⟨ok,ih⟩

theorem Chain.walk (chain : Chain C g bs h) : Walk (door g) (expand C bs) (door h) := by
  induction chain with
  | nil => exact .nil _
  | @cons a bs g _ _ _ ih =>
    rw [expand_cons]
    exact (draw_walk C a).join ih

def Maximum (g : Gate A) (es : Arrows A) (h : Gate A) :=
  Walk (door g) es (door h) ∧
    ∀ fs, Walk (door g) fs (door h) → fs.Perm es → fs = es ∨ spell fs < spell es

theorem inspect_first (ok : ∀ b ∈ a::bs, b.ok C) (start : Ready C a bs g)
    (path : Walk (aim C a) es (door g)) (sub : es ⊆ expand C (a::bs)) :
    (∃ rem, es = rest C a ++ rem) ∨
      spell (head C a::es) < spell (expand C (a::bs)) := by
  cases dst : a.dst with
  | own k v => exact Or.inl ⟨es,by simp [rest,dst]⟩
  | link n z η =>
    obtain ⟨low,len,tag,after⟩ := start n z η dst
    obtain ⟨ref,empty|⟨part,rem,c,θ,eq,hp,wp,b,hb,last⟩⟩ :=
      read_possible ok List.mem_cons_self dst low path sub
    · exact Or.inl ⟨es,by simp [rest,dst,empty,route]⟩
    rw [head_shared dst,expand_word ok]
    change (∃ rem, es = rest C a ++ rem) ∨
      a.first::spell es < a.first::(a.body ++ printed bs)
    rw [List.cons_lt_cons_self,eq,spell_append]
    rcases hp.strong ref rfl (Nat.le_refl _) with lt|⟨same,_⟩|⟨word,sm,lo,hi⟩
    · exact Or.inr (strict_extend lt hp.size _ _)
    · exact Or.inl ⟨rem,by simp only [rest,dst,same]⟩
    · right
      obtain ⟨last',next⟩ := after b hb c θ last lo hi sm
      have sub' : rem ⊆ expand C (a::bs) := fun _ he =>
        sub (eq.symm ▸ List.mem_append_right part he)
      obtain ⟨large,bound⟩ := next_prefix ok last' next wp sub'
      have lt := List.lt_of_le_of_lt bound sm
      rw [← tag] at lt
      have drop := ahead_take large len lt [] []
      rw [List.append_nil,List.append_nil] at drop
      rw [word]
      exact same_prefix _ drop

theorem maximum_step (ok : ∀ b ∈ a::bs, b.ok C) (start : Ready C a bs g)
    (source : ((a::bs).map Part.src).Nodup)
    (tail : Maximum a.dst (expand C bs) g) :
    Maximum a.src (expand C (a::bs)) g := by
  refine ⟨by rw [expand_cons]; exact (draw_walk _ _).join tail.1,?_⟩
  intro fs walk perm
  cases fs with
  | nil =>
    have := perm.length_eq
    simp [draw] at this
  | cons e fs =>
    have src : e.src = door a.src := by cases walk with | cons hs _ => exact hs
    obtain ⟨b,hb,eq,rfl⟩ := door_edge ok (perm.subset List.mem_cons_self) src
    have same := source_unique source hb List.mem_cons_self eq
    subst b
    have fromAim : Walk (aim C a) fs (door g) := by cases walk with | cons _ w => exact w
    have sub : fs ⊆ expand C (a::bs) := fun _ he => perm.subset (List.mem_cons_of_mem _ he)
    rcases inspect_first ok start fromAim sub with ⟨rem,eq⟩|lt
    · subst fs
      change (draw C a ++ rem).Perm _ at perm
      rw [expand_cons] at perm
      have pm := perm_cancel _ perm
      have after := (draw_walk C a).cancel (rs:=rem) walk
      rcases tail.2 _ after pm with rfl|lt
      · rw [expand_cons]
        exact Or.inl rfl
      · right
        rw [expand_cons]
        change spell (draw C a ++ rem) < _
        rw [spell_append,spell_append]
        exact same_prefix _ lt
    · exact Or.inr lt

theorem maximum (chain : Chain C g bs h) (source : (bs.map Part.src).Nodup) :
    Maximum g (expand C bs) h := by
  induction chain with
  | nil => exact ⟨.nil _,fun _ _ h => Or.inl h.eq_nil⟩
  | cons ok start tail ih =>
    exact maximum_step (List.forall_mem_cons.mpr ⟨ok,tail.all⟩) start source
      (ih (List.nodup_cons.mp source).2)

theorem gate_theorem (chain : Chain C g bs h) (source : (bs.map Part.src).Nodup)
    (target : (bs.map Part.dst).Nodup) :
    (expand C bs).Nodup ∧ spell (expand C bs) = printed bs ∧
      Maximum g (expand C bs) h :=
  ⟨expand_nodup chain.all source target,expand_word chain.all,maximum chain source⟩

#print axioms inspect_first
#print axioms gate_theorem
end MatrixWords.Binary
