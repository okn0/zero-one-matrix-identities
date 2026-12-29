import SuffixRouting

/-!
Extremal words of records of directed walks. Repetitions of a triple
are not given names. In particular there is no division by a factorial.
-/

namespace MatrixWords
variable {K : Type}

structure Edge (V : Type) where
  src : V
  sym : Nat
  dst : V
deriving DecidableEq, Repr

abbrev Letters {V : Type} (es : List (Edge V)) : Word := es.map Edge.sym

inductive Walk {V : Type} : V → List (Edge V) → V → Prop
  | nil (v : V) : Walk v [] v
  | cons {x y : V} {e : Edge V} {es : List (Edge V)}
      (start : e.src = x) (rest : Walk e.dst es y) : Walk x (e::es) y

variable {V : Type} {x y z : V} {ls ms rs : List (Edge V)}

theorem Walk.join (h : Walk x ls y) (r : Walk y rs z) : Walk x (ls++rs) z := by
  induction h with
  | nil => exact r
  | cons st _ ih => exact .cons st (ih r)

theorem Walk.cancel (h : Walk x ls y) (h' : Walk x (ls++rs) z) :
    Walk y rs z := by
  induction h with
  | nil => exact h'
  | cons st _ ih =>
    rw [List.cons_append] at h'
    cases h' with
    | cons _ w => exact ih w

theorem perm_cancel {α : Type} (l : List α) {m n : List α}
    (h : (l++m).Perm (l++n)) : m.Perm n := by
  induction l with
  | nil => exact h
  | cons a l ih => exact ih (List.Perm.cons_inv h)

def Extremal (x : V) (ls : List (Edge V)) (y : V) : Prop :=
  Walk x ls y ∧ ∀ ms, Walk x ms y → ms.Perm ls → ms = ls ∨ Letters ms < Letters ls

theorem same_prefix {u v : Word} (pre : Word) (h : u < v) : pre++u < pre++v := by
  induction pre with
  | nil => exact h
  | cons a l ih => exact List.cons_lt_cons_self.mpr ih

theorem strict_extend {u v : Word} (h : u < v) (len : u.length = v.length)
    (a b : Word) : u++a < v++b := by
  induction u generalizing v with
  | nil =>
    have e : v = [] := List.eq_nil_of_length_eq_zero len.symm
    subst v
    exact False.elim (List.lt_irrefl [] h)
  | cons c x ih =>
    cases v with
    | nil => simp at len
    | cons d y =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      rw [List.cons_lt_cons_iff] at h
      rw [List.cons_append, List.cons_append, List.cons_lt_cons_iff]
      rcases h with h | ⟨rfl,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨rfl,ih h len⟩

/-- A strict difference inside both finite prefixes, unaffected by any continuation. -/
def Ahead (u v : Word) := ∀ a b : Word, u++a < v++b

theorem ahead_take {u v : Word} {t : Nat}
    (lu : t ≤ u.length) (lv : t ≤ v.length)
    (h : u.take t < v.take t) : Ahead u v := by
  intro a b
  have len : (u.take t).length = (v.take t).length := by
    simp only [List.length_take, Nat.min_eq_left lu, Nat.min_eq_left lv]
  have H := strict_extend h len (u.drop t++a) (v.drop t++b)
  rw [← List.append_assoc, ← List.append_assoc, List.take_append_drop,
    List.take_append_drop] at H
  exact H

theorem split_prefix {u v : Word} {n : Nat}
    (h : n ≤ u.length) (len : n = v.length)
    (hl : u.take n < v) (right : Word) : u < v++right := by
  have L : (u.take n).length = v.length := by
    rw [List.length_take, Nat.min_eq_left h, len]
  have H := strict_extend hl L (u.drop n) right
  rwa [List.take_append_drop] at H

/-- Deterministic closed walks in a private set can be stripped first.
No remaining edge has its target in this set. -/
def Locked (I : V → Prop) (ls : List (Edge V)) :=
  (∀ e ∈ ls, I e.src ∧ I e.dst) ∧
  ∀ e ∈ ls, ∀ f ∈ ls, e.src = f.src → e = f

theorem no_return (I : V → Prop) (h : Walk x ls y)
    (outside : ¬ I x) (ok : ∀ e ∈ ls, I e.dst → I e.src) :
    ∀ e ∈ ls, ¬ I e.src := by
  induction h with
  | nil => simp
  | @cons x y a es hsrc rest ih =>
    have ha : ¬ I a.src := hsrc.symm ▸ outside
    have hd : ¬ I a.dst := fun h => ha (ok a (by simp) h)
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ha
    · exact ih hd (fun f hf => ok f (List.mem_cons_of_mem _ hf)) e he

theorem peel {I : V → Prop} (det : Locked I ls)
    (path : Walk x ls y) (other : ∀ e ∈ rs, ¬ I e.dst)
    (alt : Walk x ms z) (h : ms.Perm (ls++rs)) :
    ∃ rest, ms = ls ++ rest ∧ Walk y rest z ∧ rest.Perm rs := by
  induction path generalizing ms with
  | nil => exact ⟨ms, rfl, alt, h⟩
  | @cons x y e es start walk ih =>
    have em : e ∈ e::es := by simp
    cases alt with
    | nil => have := h.length_eq; simp at this
    | @cons _ _ a as src suf =>
      have eq : a = e := by
        have mem := h.subset (show a ∈ a::as by simp)
        rcases List.mem_append.mp mem with own | later
        · exact det.2 a own e em (src.trans start.symm)
        · have outside := other a later
          have ok : ∀ f ∈ as, I f.dst → I f.src := by
            intro f hf hdst
            rcases List.mem_append.mp (h.subset (List.mem_cons_of_mem _ hf)) with m | m
            · exact (det.1 f m).1
            · exact False.elim (other f m hdst)
          have ne : e ≠ a := fun he => outside (he ▸ (det.1 e em).2)
          have hit : e ∈ a::as := h.symm.subset (List.mem_append_left _ em)
          have remaining := (List.mem_cons.mp hit).resolve_left ne
          exact False.elim (no_return I suf outside ok e remaining (det.1 e em).1)
      subst a
      have sub : Locked I es := by
        constructor
        · exact fun a ha => det.1 a (List.mem_cons_of_mem _ ha)
        · exact fun a ha b hb => det.2 a (List.mem_cons_of_mem _ ha) b
              (List.mem_cons_of_mem _ hb)
      obtain ⟨u,hu,w,p⟩ := ih sub suf (List.Perm.cons_inv h)
      exact ⟨u,by rw [hu]; rfl,w,p⟩

theorem prepend_locked {I : V → Prop} (det : Locked I ls)
    (path : Walk x ls y) (other : ∀ e ∈ rs, ¬ I e.dst)
    (win : Extremal y rs z) : Extremal x (ls++rs) z := by
  refine ⟨path.join win.1, ?_⟩
  intro alt w p
  obtain ⟨l,rfl,walk,perm⟩ := peel det path other w p
  rcases win.2 l walk perm with rfl | lt
  · exact Or.inl rfl
  right
  simp only [Letters, List.map_append]
  exact same_prefix _ lt

#print axioms peel
#print axioms prepend_locked
end MatrixWords
