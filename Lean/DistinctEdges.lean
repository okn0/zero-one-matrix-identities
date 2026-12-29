import SwitchingPaths

/-!
A chronological list of pieces and its expanded shared paths.
Private pieces remain as labelled single steps. Different occurrences
use different gates, even when internal vertices may coincide.
-/
namespace MatrixWords.Binary
open Point

structure Part (A : Type) where
  src : Gate A
  dst : Gate A
  first : Nat
  body : Word
deriving DecidableEq,Repr

variable {A : Type} {C : Layout A} {n m : A} {y z c d i j t r : Nat}
  {η θ u v : Word} {e : Edge (Point A)} {es : Arrows A}
  {s a b : Part A} {bs : List (Part A)} {g h : Gate A}

def Part.word (s : Part A) : Word := s.first :: s.body
def Part.ok (C : Layout A) (s : Part A) : Prop :=
  match s.dst with
  | .own _ u => s.body = u
  | .link n _ η => (C n).Valid s.body η

def aim (C : Layout A) (s : Part A) :=
  match s.dst with
  | .own k u => door (.own k u)
  | .link n z η => node C n z η s.body

def head (C : Layout A) (s : Part A) : Edge (Point A) :=
  ⟨door s.src,s.first,aim C s⟩

def rest (C : Layout A) (s : Part A) : Arrows A :=
  match s.dst with
  | .own _ _ => []
  | .link n z η => route C n z η s.body

def draw (C : Layout A) (s : Part A) := head C s :: rest C s
def expand (C : Layout A) (bs : List (Part A)) := bs.flatMap (draw C)
def printed (bs : List (Part A)) := bs.flatMap Part.word

@[simp] theorem expand_cons (C : Layout A) (a : Part A) (bs : List (Part A)) :
    expand C (a::bs) = draw C a ++ expand C bs := List.flatMap_cons

theorem draw_walk (C : Layout A) (s : Part A) :
    Walk (door s.src) (draw C s) (door s.dst) := by
  refine .cons rfl ?_
  change Walk (aim C s) (rest C s) _
  cases eq : s.dst with
  | own => simp only [aim,rest,eq]; exact .nil _
  | link => simp only [aim,rest,eq]; exact route_ok _ _ _ _ _

theorem head_shared (he : s.dst = .link n z η) (C : Layout A) (es : Arrows A) :
    spell (head C s::es) = s.first :: spell es := by
  have eq : text (head C s) = [s.first] := by
    simp only [text,head,aim,he]
    cases s.body <;> rfl
  simp [spell,eq]

theorem draw_word (ok : s.ok C) : spell (draw C s) = s.word := by
  cases he : s.dst with
  | own k w =>
    simp only [Part.ok,he] at ok
    simp [spell,draw,head,text,rest,aim,he,Part.word,ok]
  | link n z η =>
    rw [draw,head_shared he]
    simp [rest,he,Part.word]

theorem expand_word (ok : ∀ b ∈ bs, b.ok C) : spell (expand C bs) = printed bs := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    rw [expand_cons,spell_append,draw_word (ok _ List.mem_cons_self),
      ih (fun _ hx => ok _ (List.mem_cons_of_mem _ hx))]
    exact List.flatMap_cons.symm

theorem mem_route (ok : (C n).Valid u η) (he : e ∈ route C n z η u) :
    ∃ a v, v.length < u.length ∧ (C n).Valid (a::v) η ∧ e = step C n z η a v := by
  induction u with
  | nil => simp [route] at he
  | cons a u ih =>
    rcases List.mem_cons.mp he with rfl|he
    · exact ⟨a,u,Nat.lt_succ_self _,ok,rfl⟩
    · obtain ⟨b,v,lt,ho,eq⟩ := ih ok.tail he
      exact ⟨b,v,Nat.lt_succ_of_lt lt,ho,eq⟩

theorem mem_rest (ok : s.ok C) (he : e ∈ rest C s) :
    ∃ n z η a v, s.dst = .link n z η ∧ (C n).Valid (a::v) η ∧
      e = step C n z η a v := by
  cases h : s.dst with
  | own => simp [rest,h] at he
  | link n z η =>
    simp only [Part.ok,h] at ok
    simp only [rest,h] at he
    obtain ⟨a,v,_,hv,eq⟩ := mem_route ok he
    exact ⟨n,z,η,a,v,rfl,hv,eq⟩

theorem mem_expansion (ok : ∀ b ∈ bs, b.ok C) (he : e ∈ expand C bs) :
    ∃ a ∈ bs, e = head C a ∨ ∃ n z η b v,
      a.dst = .link n z η ∧ (C n).Valid (b::v) η ∧ e = step C n z η b v := by
  obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp he
  exact ⟨a,ha,(List.mem_cons.mp mem).imp_right (mem_rest (ok _ ha))⟩

theorem step_injective {a b : Nat}
    (ok : (C n).Valid (a::u) η) (ok' : (C m).Valid (b::v) θ)
    (eq : step C n z η a u = step C m c θ b v) :
    Gate.link n z η = .link m c θ := by
  have src := congrArg Edge.src eq
  have letter : a = b := congrArg Edge.sym eq
  have dst := congrArg Edge.dst eq
  simp only [step,node,Point.inside.injEq,Nat.succ.injEq] at src
  obtain ⟨rfl,len,hs⟩ := src
  subst b
  cases u with
  | nil =>
    cases v with
    | nil => exact Point.door.inj dst
    | cons => simp at len
  | cons a u =>
    cases v with
    | nil => simp at len
    | cons b v =>
      have hd := (Point.inside.inj dst).2.2
      obtain ⟨rfl,_,rfl⟩ := Ranking.no_duplicate ok ok' len hs hd
      rfl

theorem no_gate (ok : s.ok C) (he : e ∈ rest C s) (g : Gate A) :
    e.src ≠ door g := by
  obtain ⟨n,z,η,a,v,_,_,rfl⟩ := mem_rest ok he
  simp [step,node]

theorem route_nodup (ok : (C n).Valid u η) (z : Nat) :
    (route C n z η u).Nodup := by
  induction u with
  | nil => simp [route]
  | cons a u ih =>
    refine List.nodup_cons.mpr ⟨?_,ih ok.tail⟩
    intro he
    obtain ⟨b,v,lt,_,eq⟩ := mem_route ok.tail he
    have src := congrArg Edge.src eq
    simp only [step,node,Point.inside.injEq,Nat.succ.injEq] at src
    omega

theorem draw_nodup (ok : s.ok C) : (draw C s).Nodup := by
  refine List.nodup_cons.mpr ⟨fun he => no_gate ok he s.src rfl,?_⟩
  cases eq : s.dst with
  | own => simp [rest,eq]
  | link n z η =>
    simp only [Part.ok,eq] at ok
    simp only [rest,eq]
    exact route_nodup ok _

theorem expand_nodup (ok : ∀ a ∈ bs, a.ok C)
    (source : (bs.map Part.src).Nodup) (target : (bs.map Part.dst).Nodup) :
    (expand C bs).Nodup := by
  induction bs with
  | nil => simp [expand]
  | cons a bs ih =>
    obtain ⟨src,ss⟩ := List.nodup_cons.mp source
    obtain ⟨dst,tt⟩ := List.nodup_cons.mp target
    have cur := ok a List.mem_cons_self
    have later : ∀ b ∈ bs, b.ok C := fun _ h => ok _ (List.mem_cons_of_mem _ h)
    rw [expand_cons]
    refine List.nodup_append.mpr ⟨draw_nodup cur,ih later ss tt,?_⟩
    rintro e he _ hf rfl
    obtain ⟨b,hb,ef⟩ := List.mem_flatMap.mp hf
    have next := later _ hb
    rcases List.mem_cons.mp he with rfl|he
    · rcases List.mem_cons.mp ef with eq|hf
      · have side : a.src = b.src := Point.door.inj (congrArg Edge.src eq)
        exact src (List.mem_map.mpr ⟨b,hb,side.symm⟩)
      · exact no_gate next hf a.src rfl
    · rcases List.mem_cons.mp ef with rfl|hf
      · exact no_gate cur he b.src rfl
      obtain ⟨_,_,_,_,_,d1,o1,e1⟩ := mem_rest cur he
      obtain ⟨_,_,_,_,_,d2,o2,e2⟩ := mem_rest next hf
      have same := step_injective o1 o2 (e1.symm.trans e2)
      exact dst (List.mem_map.mpr ⟨b,hb,(d1.trans (same.trans d2.symm)).symm⟩)

theorem source_unique (source : (bs.map Part.src).Nodup)
    (ha : a ∈ bs) (hb : b ∈ bs) (eq : a.src = b.src) : a = b := by
  induction bs with
  | nil => contradiction
  | cons s bs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp source
    rcases List.mem_cons.mp ha with rfl|ha0 <;> rcases List.mem_cons.mp hb with rfl|hb0
    · rfl
    · exact False.elim (no (List.mem_map.mpr ⟨_,hb0,eq.symm⟩))
    · exact False.elim (no (List.mem_map.mpr ⟨_,ha0,eq⟩))
    · exact ih nd ha0 hb0

theorem door_edge (ok : ∀ b ∈ bs, b.ok C) (he : e ∈ expand C bs)
    (src : e.src = door g) : ∃ a ∈ bs, a.src = g ∧ e = head C a := by
  obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp he
  rcases List.mem_cons.mp mem with rfl|mem
  · exact ⟨a,ha,Point.door.inj src,rfl⟩
  · exact False.elim (no_gate (ok _ ha) mem g src)

#print axioms expand_nodup
#print axioms expand_word
end MatrixWords.Binary
