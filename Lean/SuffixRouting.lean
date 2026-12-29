import Std

/-!
Suffix ranks for shared directed walks. Each row is an allowed ending of
a piece. Duplicate rows are allowed. Only rows long enough at the level in
question enter the order statistic. No algebra or finite test result is
assumed in the proofs.
-/

namespace MatrixWords

abbrev Word := List Nat
abbrev Table := List Word

def ending (w : Word) (t : Nat) : Word := w.drop (w.length - t)

def occurs (T : Table) (s : Word) : Prop :=
  ∃ w ∈ T, s.length ≤ w.length ∧ ending w s.length = s

def score (w s : Word) : Nat :=
  if s.length ≤ w.length ∧ ending w s.length < s then 1 else 0

def rank (T : Table) (s : Word) := (T.map (fun w => score w s)).sum

theorem ending_tail {w : Word} {t : Nat} (h : t + 1 ≤ w.length) :
    (ending w (t+1)).tail = ending w t := by
  unfold ending
  rw [List.tail_drop]
  rw [show w.length - (t+1) + 1 = w.length - t by omega]

theorem occurs_tail {T : Table} {x : Word} {a : Nat}
    (h : occurs T (a :: x)) : occurs T x := by
  obtain ⟨w, hw, hs, hx⟩ := h
  simp only [List.length_cons] at hs hx
  refine ⟨w, hw, by omega, ?_⟩
  rw [← ending_tail hs, hx, List.tail_cons]

@[simp] theorem rank_cons (w : Word) (T : Table) (x : Word) :
    rank (w :: T) x = score w x + rank T x := by
  simp [rank]

@[simp] theorem rank_empty (T : Table) : rank T [] = 0 := by
  induction T with
  | nil => rfl
  | cons w T ih =>
    have he : ending w 0 = [] := by simp [ending]
    simp [ih, score, he]

theorem rank_bound (T : Table) (s : Word) : rank T s ≤ T.length := by
  induction T with
  | nil => exact Nat.le_refl 0
  | cons w T ih =>
    rw [rank_cons, List.length_cons]
    unfold score
    split <;> omega

theorem score_mono {s t : Word} (w : Word)
    (len : s.length = t.length) (hlt : s < t) :
    score w s ≤ score w t := by
  unfold score
  rw [len]
  split
  · rename_i h
    have h' := List.lt_trans h.2 hlt
    rw [if_pos ⟨h.1,h'⟩]
    exact Nat.le_refl _
  · exact Nat.zero_le _

theorem rank_mono {s t : Word} (T : Table) (len : s.length = t.length)
    (hlt : s < t) : rank T s ≤ rank T t := by
  induction T with
  | nil => exact Nat.le_refl 0
  | cons w T ih =>
    rw [rank_cons, rank_cons]
    exact Nat.add_le_add (score_mono w len hlt) ih

theorem rank_strict {T : Table} {s t : Word} (hs : occurs T s)
    (len : s.length = t.length) (hlt : s < t) : rank T s < rank T t := by
  induction T with
  | nil => simp [occurs] at hs
  | cons w T ih =>
    obtain ⟨u, hu, hu', he⟩ := hs
    rw [rank_cons, rank_cons]
    rcases List.mem_cons.mp hu with eq | hu
    · subst u
      have e1 : score w s = 0 := by simp [score, he, List.lt_irrefl]
      have e2 : score w t = 1 := by
        unfold score
        rw [← len, he, if_pos ⟨hu', hlt⟩]
      have := rank_mono T len hlt
      omega
    · have := ih ⟨u, hu, hu', he⟩
      have := score_mono w len hlt
      omega

/-- A row between two strings with a common first letter still lies
between the strings when that letter is erased. -/
theorem strip_interval {w x y : Word} {a : Nat}
    (len : x.length = y.length) (ok : x.length + 1 ≤ w.length)
    (l : a :: x ≤ ending w (x.length + 1))
    (r : ending w (x.length + 1) < a :: y) :
    x ≤ ending w x.length ∧ ending w x.length < y := by
  rw [← ending_tail ok]
  cases h : ending w (x.length + 1) with
  | nil =>
    have hlen := congrArg List.length h
    simp only [ending, List.length_drop, List.length_nil] at hlen
    omega
  | cons b z =>
    rw [h] at l r
    rw [List.cons_lt_cons_iff] at r
    rw [List.le_iff_lt_or_eq, List.cons_lt_cons_iff, List.cons.injEq] at l
    simp only [List.tail_cons]
    rw [List.le_iff_lt_or_eq]
    grind

theorem score_gap (w : Word) {x y : Word} (a : Nat) (len : x.length = y.length)
    (h : x < y) :
    score w (a::y) + score w x ≤ score w (a::x) + score w y := by
  have hx := score_mono w len h
  have hx' : score w (a::x) ≤ score w (a::y) :=
    score_mono w (by simp [len]) (List.cons_lt_cons_self.mpr h)
  by_cases eq : score w (a::x) = score w (a::y)
  · omega
  have hy : score w (a::y) = 1 := by
    have h' : score w (a::y) ≤ 1 := by unfold score; split <;> omega
    omega
  have h0 : score w (a::x) = 0 := by omega
  unfold score at hy h0
  simp only [List.length_cons, ← len] at hy h0
  split at hy
  next H =>
    have low : a :: x ≤ ending w (x.length+1) := by
      apply List.not_lt.mp
      intro he
      rw [if_pos ⟨H.1, he⟩] at h0
      omega
    have bounds := strip_interval len H.1 low H.2
    have neg := List.not_lt.mpr bounds.1
    have pos : x.length ≤ w.length := by have := H.1; omega
    unfold score
    simp only [List.length_cons, ← len, neg, bounds.2, pos]
    split <;> split <;> simp_all <;> omega
  next => omega

theorem rank_gap (T : Table) {x y : Word} (a : Nat) (len : x.length = y.length)
    (h : x ≤ y) :
    rank T (a::y) + rank T x ≤ rank T (a::x) + rank T y := by
  rcases List.le_iff_lt_or_eq.mp h with h | rfl
  · induction T with
    | nil => exact Nat.le_refl 0
    | cons w T ih =>
      simp only [rank_cons]
      have := score_gap w a len h
      omega
  · exact Nat.le_refl _

/-- Successive target indices on the reference path. -/
def targets (T : Table) (b : Nat) : Word → List Nat
  | [] => []
  | _::x => (b+rank T x) :: targets T b x

/-- A possible path at levels |s| through zero. At every step the
alternative may freely choose a different zone b' at least b, and a
different row. This relaxation even allows reuse of the same edge. -/
inductive Route (T : Table) (b : Nat) : Nat → Word → List Nat → Prop
  | stop {j : Nat} (h : b ≤ j) : Route T b j [] []
  | step {a : Nat} {v xs : Word} {b' : Nat} {js : List Nat}
      (time : b ≤ b') (admit : occurs T (a::v)) (len : v.length = xs.length)
      (rest : Route T b (b' + rank T v) xs js) :
      Route T b (b' + rank T (a::v)) (a::xs) ((b'+rank T v)::js)

theorem reference {T : Table} {b : Nat} {x : Word} (hx : occurs T x) :
    Route T b (b+rank T x) x (targets T b x) := by
  induction x with
  | nil => exact Route.stop (by simp)
  | cons a x ih =>
    exact Route.step (Nat.le_refl _) hx rfl (ih (occurs_tail hx))

/-- If the spelling is not smaller then every index and every letter is
forced, including the starting index. -/
theorem comparison {T : Table} {b j : Nat} {x s : Word} {js : List Nat}
    (path : Route T b j x js)
    (hs : occurs T s) (len : x.length = s.length) (h : j ≤ b + rank T s) :
    x < s ∨ (x = s ∧ j = b + rank T s ∧ js = targets T b s) := by
  induction path generalizing s with
  | @stop j hj =>
    cases s with
    | nil =>
      right
      simp only [rank_empty, Nat.add_zero, targets] at *
      exact ⟨trivial, by omega, trivial⟩
    | cons => simp at len
  | @step c v xs b' js time avail stepLen rest ih =>
    cases s with
    | nil => simp at len
    | cons a u =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      have lv : v.length = u.length := stepLen.trans len
      have hle : c::v ≤ a::u := by
        apply List.not_lt.mp
        intro rev
        have hlt : a::u < c::v := rev
        have := rank_strict hs (by simp [lv]) hlt
        omega
      have cases' : c < a ∨ (c = a ∧ v ≤ u) := by
        rw [List.le_iff_lt_or_eq, List.cons_lt_cons_iff, List.cons.injEq] at hle
        rw [List.le_iff_lt_or_eq]
        grind
      rcases cases' with head | ⟨eq,tail⟩
      · left; exact List.cons_lt_cons_iff.mpr (Or.inl head)
      subst c
      have gap := rank_gap T a lv tail
      rcases ih (occurs_tail hs) len (by omega) with lt | ⟨e, he, hit⟩
      · left; exact List.cons_lt_cons_self.mpr lt
      · right
        exact ⟨by rw [e], by omega, by simp [targets, he, hit]⟩

#print axioms rank_gap
#print axioms rank_strict
#print axioms reference
#print axioms comparison

end MatrixWords
