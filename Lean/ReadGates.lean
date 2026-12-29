import DistinctEdges

/-!
Recover the abstract path from an actual walk. In particular, it need
not contain a whole copy of the pieces whose edges it uses. The next
gate supplies a tag even when the competing walk ends at a wrong gate.
-/
namespace MatrixWords.Binary
open Point
variable {A : Type} {C : Layout A} {n m : A} {y z c d i j t r : Nat}
  {η θ u v : Word} {e : Edge (Point A)} {es fs : Arrows A}
  {s a b : Part A} {bs : List (Part A)} {g h : Gate A}

def Low (bs : List (Part A)) (n : A) (z r : Nat) : Prop :=
  ∀ a ∈ bs, ∀ k v, a.dst = .link n k v → z ≤ k+r

theorem split_inside (ok : ∀ b ∈ bs, b.ok C) (low : Low bs n z r)
    (path : Walk (inside n t j) es (door g)) (sub : es ⊆ expand C bs) :
    ∃ part rem c θ, es = part ++ rem ∧ Hop C n z r t j part c θ ∧
      Walk (door (.link n c θ)) rem (door g) ∧ ∃ a ∈ bs, a.dst = .link n c θ := by
  induction es generalizing t j with
  | nil => cases path
  | cons e es ih =>
    cases path with
    | cons src suffix =>
      obtain ⟨a,ha,mem⟩ := mem_expansion ok (sub List.mem_cons_self)
      rcases mem with rfl|⟨m,y,φ,b,u,dst,ho,eq⟩
      · contradiction
      subst e
      simp only [step,node,Point.inside.injEq] at src
      obtain ⟨rfl,rfl,rfl⟩ := src
      have le := low a ha y φ dst
      cases u with
      | nil => exact ⟨[_],es,y,φ,rfl,.last le ho,suffix,a,ha,dst⟩
      | cons d v =>
        obtain ⟨part,rem,c,θ,rfl,hp,wp,mem⟩ := ih suffix
          (fun _ he => sub (List.mem_cons_of_mem _ he))
        exact ⟨_::part,rem,c,θ,rfl,.more le ho hp,wp,mem⟩

theorem read_possible (ok : ∀ b ∈ bs, b.ok C) (ha : a ∈ bs)
    (dst : a.dst = .link n z η) (low : Low bs n z r)
    (path : Walk (aim C a) es (door g)) (sub : es ⊆ expand C bs) :
    (C n).Valid a.body η ∧
    (a.body = [] ∨ ∃ part rem c θ, es = part ++ rem ∧
      Hop C n z r a.body.length (z+(C n).place a.body η) part c θ ∧
      Walk (door (.link n c θ)) rem (door g) ∧ ∃ b ∈ bs, b.dst = .link n c θ) := by
  have localOk := ok _ ha
  simp only [Part.ok,dst] at localOk
  refine ⟨localOk,?_⟩
  simp only [aim,dst] at path
  cases h : a.body with
  | nil => exact Or.inl rfl
  | cons d v =>
    rw [h] at path
    exact Or.inr (split_inside ok low path sub)

def NotEarly (C : Layout A) (bs : List (Part A)) (a : Part A) :=
  ∀ n z η, a.dst = .link n z η → Low bs n z (C n).R

theorem frame (ok : ∀ b ∈ bs, b.ok C) (ha : a ∈ bs)
    (le : NotEarly C bs a)
    (path : Walk (aim C a) es (door g)) (sub : es ⊆ expand C bs) :
    ∃ w u, spell (head C a::es) = w++u ∧ w.length = a.word.length ∧ w ≤ a.word := by
  cases dst : a.dst with
  | own k v =>
    have he : spell (head C a::es) = a.word ++ spell es := by
      have ho := ok _ ha
      simp only [Part.ok,dst] at ho
      simp [spell,head,text,aim,Part.word,dst,ho]
    exact ⟨_,_,he,rfl,List.le_refl _⟩
  | link n z η =>
    rw [head_shared dst]
    obtain ⟨ref,empty|⟨part,rem,c,θ,h,p,_⟩⟩ :=
      read_possible ok ha dst (le _ _ _ dst) path sub
    · exact ⟨a.word,spell es,by simp [Part.word,empty],rfl,List.le_refl _⟩
    · have cmp := p.weak (i:=0) ref rfl (by simpa using ref.short) (by simp)
      rw [h,spell_append]
      exact ⟨a.first::spell part,spell rem,rfl,by simp [Part.word,p.size],
        List.cons_le_cons_iff.mpr (Or.inr ⟨rfl,cmp⟩)⟩

theorem take_mono (le : u ≤ v) (t : Nat) : u.take t ≤ v.take t := by
  induction t generalizing u v with
  | zero => exact List.le_refl _
  | succ t ih =>
    cases u with
    | nil => exact List.nil_le _
    | cons a u =>
      cases v with
      | nil => simp at le
      | cons b v =>
        rcases List.cons_le_cons_iff.mp le with lt|⟨rfl,restLe⟩
        · exact List.cons_le_cons_iff.mpr (Or.inl lt)
        · exact List.cons_le_cons_iff.mpr (Or.inr ⟨rfl,ih restLe⟩)

theorem next_prefix (ok : ∀ b ∈ bs, b.ok C) (final : h ≠ g)
    (after : ∀ a ∈ bs, a.src = h →
      t ≤ a.word.length ∧ a.word.take t = θ ∧ NotEarly C bs a)
    (path : Walk (door h) es (door g)) (sub : es ⊆ expand C bs) :
    t ≤ (spell es).length ∧ (spell es).take t ≤ θ := by
  cases es with
  | nil => cases path; contradiction
  | cons e es =>
    cases path with
    | cons src tail =>
      obtain ⟨a,ha,eq,rfl⟩ := door_edge ok (sub List.mem_cons_self) src
      obtain ⟨len,prefixEq,low⟩ := after a ha eq
      obtain ⟨w,u,he,size,cmp⟩ :=
        frame ok ha low tail (fun _ he => sub (List.mem_cons_of_mem _ he))
      rw [he,List.length_append,List.take_append_of_le_length (by omega : t ≤ w.length)]
      exact ⟨by omega,prefixEq ▸ take_mono cmp t⟩

#print axioms split_inside
#print axioms next_prefix
end MatrixWords.Binary
