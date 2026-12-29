import RankedInteriors

/-!
Proposition on joining pieces. One block carries a nonempty normal
part and, optionally, a private directed circuit at its initial gate.
The hypotheses below are about the list of blocks, not about alternative
walks. All competing walks of the resulting record are quantified over.
-/
namespace MatrixWords

structure Block (K : Type) where
  src : Port K
  dst : Port K
  sym : Nat
  body : Word
  ring : Word := []
  reps : Nat := 0
deriving Repr

variable {K : Type} {T : Catalog K} {p : Port K}
  {a b c : Block K} {bs : List (Block K)} {e : Step K}

def Block.normal (a : Block K) : Word := a.sym :: a.body
def Block.content (a : Block K) := copies a.ring a.reps ++ a.normal
def jump (T : Catalog K) (a : Block K) : Step K :=
  ⟨gate a.src, a.sym, atRow T a.dst a.body⟩
def forward (T : Catalog K) (a : Block K) : Trace K :=
  jump T a :: lane T a.dst a.body
def draw (T : Catalog K) (a : Block K) : Trace K :=
  turns a.src a.ring a.reps ++ forward T a
def program (T : Catalog K) (bs : List (Block K)) : Trace K :=
  bs.flatMap (draw T)
def plain (T : Catalog K) (a : Block K) (bs : List (Block K)) :=
  forward T a ++ program T bs

@[simp] theorem program_cons (T : Catalog K) (a : Block K) (bs : List (Block K)) :
    program T (a::bs) = turns a.src a.ring a.reps ++ plain T a bs := by
  simp [program,draw,plain,List.append_assoc]

theorem forward_walk (T : Catalog K) (a : Block K) :
    Walk (gate a.src) (forward T a) (gate a.dst) :=
  .cons rfl (lane_walk T a.dst a.body)

@[simp] theorem forward_word (T : Catalog K) (a : Block K) :
    Letters (forward T a) = a.normal :=
  congrArg (List.cons a.sym) (lane_word T a.dst a.body)

@[simp] theorem forward_length (T : Catalog K) (a : Block K) :
    (forward T a).length = a.normal.length := by
  simpa only [Letters,List.length_map] using congrArg List.length (forward_word T a)

theorem program_word (T : Catalog K) (bs : List (Block K)) :
    Letters (program T bs) = bs.flatMap Block.content := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    rw [program_cons,plain,List.flatMap_cons]
    unfold Letters at *
    rw [List.map_append,List.map_append,ih]
    change Letters (turns a.src a.ring a.reps) ++ (Letters (forward T a) ++ _) = _
    rw [turns_letters,forward_word,Block.content,List.append_assoc]

/-- Conditions on the suffix of a chronological list at its first block. -/
structure Conditions (a : Block K) (bs : List (Block K)) : Prop where
  order : ∀ b ∈ bs, b.src = a.src → b.reps = 0 ∧ Ahead b.normal a.normal
  time : ∀ b ∈ a::bs, b.src = a.src →
    ∀ c ∈ a::bs, c.dst.1 = b.dst.1 → b.dst.2 ≤ c.dst.2
  first : a.reps ≠ 0 → a.dst ≠ a.src
  isolated : a.reps ≠ 0 → ∀ b ∈ bs, b.src ≠ a.src ∧ b.dst ≠ a.src

inductive Plan : Port K → List (Block K) → Port K → Prop
  | nil (p : Port K) : Plan p [] p
  | cons {a : Block K} {bs : List (Block K)} {z : Port K}
      (localOK : Conditions a bs) (rest : Plan a.dst bs z) :
      Plan a.src (a::bs) z

def InTable (T : Catalog K) (bs : List (Block K)) : Prop :=
  ∀ b ∈ bs, occurs (T b.dst.1) b.body

theorem forward_gate (mem : e ∈ forward T a) (src : e.src = gate p) :
    a.src = p ∧ e = jump T a := by
  rcases List.mem_cons.mp mem with rfl | later
  · exact ⟨gate_inj.mp src,rfl⟩
  obtain ⟨x,y,_,rfl,_⟩ := mem_lane later
  simp [atRow,gate] at src

theorem forward_end (mem : e ∈ forward T a) (reg : region p e.dst) : a.dst = p := by
  have aux (s : Word) (h : region p (atRow T a.dst s)) : a.dst = p := by
    have hz : s.length = 0 := region_level h
    rw [List.eq_nil_of_length_eq_zero hz,at_empty] at h
    exact (region_gate _ _).mp h
  rcases List.mem_cons.mp mem with rfl | later
  · exact aux _ reg
  obtain ⟨x,y,_,rfl,_⟩ := mem_lane later
  exact aux _ reg

theorem plain_gate (ok : Conditions a bs) (mem : e ∈ plain T a bs)
    (src : e.src = gate a.src) :
    e = jump T a ∨ ∃ b ∈ bs, b.src = a.src ∧ e = jump T b := by
  rcases List.mem_append.mp mem with own | later
  · exact Or.inl (forward_gate own src).2
  obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp later
  rcases List.mem_append.mp he with circ | forwardMem
  · have loc := ((turns_locked _ _ _).1 e circ).1
    rw [src,region_gate] at loc
    rw [(ok.order b hb loc.symm).1,turns_nil] at circ
    simp at circ
  · exact Or.inr ⟨b,hb,forward_gate forwardMem src⟩

theorem plain_outside (ok : Conditions a bs) (h : a.reps ≠ 0)
    (mem : e ∈ plain T a bs) : ¬region a.src e.dst := by
  intro reg
  rcases List.mem_append.mp mem with here | later
  · exact ok.first h (forward_end here reg)
  obtain ⟨b,hb,he⟩ := List.mem_flatMap.mp later
  have fresh := ok.isolated h b hb
  rcases List.mem_append.mp he with circ | other
  · exact fresh.1 (region_unique (((turns_locked _ _ _).1 e circ).2) reg)
  · exact fresh.2 (forward_end other reg)

theorem plain_allowed (ht : InTable T (a::bs)) (ok : Conditions a bs)
    (hb : b ∈ a::bs) (source : b.src = a.src) (mem : e ∈ plain T a bs) :
    Allowed T b.dst e := by
  have step (c : Block K) (hc : c ∈ a::bs) (h : e ∈ forward T c) :
      Allowed T b.dst e := by
    rcases List.mem_cons.mp h with rfl | later
    · exact gate_allowed (x:=c.src) rfl
    · exact lane_allowed later (ht c hc) (ok.time b hb source c hc)
  rcases List.mem_append.mp mem with here | later
  · exact step a (List.mem_cons_self) here
  obtain ⟨c,hc,he⟩ := List.mem_flatMap.mp later
  rcases List.mem_append.mp he with circ | other
  · exact ring_allowed (((turns_locked _ _ _).1 e circ).1)
  · exact step c (List.mem_cons_of_mem _ hc) other

theorem plain_size (T : Catalog K) (hb : b ∈ a::bs) :
    b.normal.length ≤ (plain T a bs).length := by
  rw [plain,List.length_append]
  rcases List.mem_cons.mp hb with rfl | hb
  · rw [forward_length]; omega
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hb
  unfold program
  rw [List.flatMap_append,List.flatMap_cons]
  simp only [draw,List.length_append,forward_length]
  omega

theorem selected {es : Trace K} {z : Site K}
    (ht : InTable T (a::bs)) (ok : Conditions a bs)
    (hb : b ∈ a::bs) (source : b.src = a.src)
    (walk : Walk (jump T b).dst es z)
    (perm : (jump T b::es).Perm (plain T a bs)) :
    ∃ segment tail, jump T b::es = segment++tail ∧
      (segment = forward T b ∨
        (Letters segment < b.normal ∧ (Letters segment).length = b.normal.length)) := by
  have le := plain_size (a:=a) T hb
  rw [← perm.length_eq,Block.normal,List.length_cons,List.length_cons] at le
  have enough : b.body.length ≤ es.length := by omega
  have allow : ∀ e ∈ es, Allowed T b.dst e :=
    fun e he => plain_allowed ht ok hb source (perm.subset (List.mem_cons_of_mem _ he))
  have result := interior_max (ht b hb) enough walk allow
  refine ⟨jump T b :: es.take b.body.length, es.drop b.body.length, ?_, ?_⟩
  · rw [List.cons_append,List.take_append_drop]
  rcases result with h | h
  · left; rw [h]; rfl
  · right
    constructor
    · exact List.cons_lt_cons_self.mpr h
    · simp only [Block.normal,Letters,List.length_map,List.length_cons,List.length_take,
        Nat.min_eq_left enough]

theorem plain_extremal {z : Site K}
    (ht : InTable T (a::bs)) (ok : Conditions a bs)
    (tail : Extremal (gate a.dst) (program T bs) z) :
    Extremal (gate a.src) (plain T a bs) z := by
  refine ⟨(forward_walk T a).join tail.1, ?_⟩
  intro es path perm
  cases es with
  | nil =>
    have := perm.length_eq
    simp [plain,forward] at this
  | cons e l =>
    have em := perm.subset (List.mem_cons_self)
    have src : e.src = gate a.src := by cases path with | cons st => exact st
    have suffix : Walk e.dst l z := by cases path with | cons _ rest => exact rest
    rcases plain_gate ok em src with rfl | ⟨b,hb,hs,rfl⟩
    · obtain ⟨part,rem,eq,hpart⟩ :=
        selected ht ok (b:=a) List.mem_cons_self rfl suffix perm
      rw [eq] at perm path ⊢
      rcases hpart with rfl | ⟨lt,len⟩
      · have after := (forward_walk T a).cancel path
        have pm : rem.Perm (program T bs) := perm_cancel (forward T a) perm
        rcases tail.2 _ after pm with rfl | lt
        · exact Or.inl rfl
        right
        simp only [plain,Letters,List.map_append]
        exact same_prefix _ lt
      · right
        simp only [plain,Letters,List.map_append]
        rw [show List.map Edge.sym (forward T a) = a.normal from forward_word T a]
        exact strict_extend lt len _ _
    · obtain ⟨part,rem,eq,hpart⟩ :=
        selected ht ok (List.mem_cons_of_mem _ hb) hs suffix perm
      right
      rw [eq]
      simp only [plain,Letters,List.map_append]
      rw [show List.map Edge.sym (forward T a) = a.normal from forward_word T a]
      have cmp := (ok.order b hb hs).2 (Letters rem) (Letters (program T bs))
      rcases hpart with rfl | ⟨lt,len⟩
      · rw [show List.map Edge.sym (forward T b) = b.normal from forward_word T b]
        exact cmp
      · exact List.lt_trans (strict_extend lt len _ (Letters rem)) cmp

/-- The joining theorem, for arbitrary finite lists and an arbitrary catalog. -/
theorem joining {x z : Port K} (ht : InTable T bs) (h : Plan x bs z) :
    Extremal (gate x) (program T bs) (gate z) := by
  induction h with
  | nil p => exact ⟨.nil _,fun _ _ pm => Or.inl pm.eq_nil⟩
  | @cons a l z ok rest ih =>
    have tail := ih (fun b hb => ht b (List.mem_cons_of_mem _ hb))
    have win := plain_extremal ht ok tail
    rw [program_cons]
    by_cases h : a.reps = 0
    · rw [h,turns_nil,List.nil_append]
      exact win
    · exact prepend_locked (turns_locked _ _ _) (turns_walk _ _ _)
        (fun _ mem => plain_outside ok h mem) win

#print axioms program_word
#print axioms joining

end MatrixWords
