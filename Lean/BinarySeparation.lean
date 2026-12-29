import TotalLength
import GroupedClocks

/-!
Separation by actual binary matrices for any chronological list with
valid interval replacements and a vertex budget. The proof puts
the ingredients together without passing to any prime field.
-/
namespace MatrixWords.Binary

def Separates (n : Nat) (w : Word) :=
  ∃ f, Span (Row n) f ∧ f w = 1 ∧ ∀ v : Word,
    v.length < w.length ∨ (v.length = w.length ∧ w < v) → f v = 0

variable {A : Type} [DecidableEq A] {s t : A} {T : List (Edge A)}
  {D : Setup A} {p : Trip A} {w : Word} {n : Nat}
  {g : Edge A → List Nat → Int}

def Best (s : A) (T : List (Edge A)) (t : A) (D : Setup A) : Prop :=
  Walk s T t ∧ ∀ R, Walk s R t → R.Perm T → R=T ∨ original D R < original D T

theorem nonzero_path (nd : T.Nodup) (best : Best s T t D)
    (ok : Select D T g) (hw : w.length ≤ (original D T).length)
    (mem : p ∈ trips T D t s w) (sig : tensor g p T ≠ 0) :
    w.length = (original D T).length ∧
      ((p = intended D T ∧ w = original D T) ∨ w < original D T) := by
  obtain ⟨walk,sub,text⟩ := trip_iff.mp mem
  have len := charged D nd sub
  rw [text] at len
  obtain ⟨lo,force⟩ := surviving ok sig
  have good := force (by omega)
  have eq := normal_trip sub good
  have spelling : w = original D (p.map Prod.fst) :=
    text.symm.trans ((congrArg (issued D) eq).trans (planned_text _ _))
  refine ⟨by omega,?_⟩
  rcases best.2 _ walk (normal_perm nd sub good) with e|h
  · rw [e] at eq spelling
    exact Or.inl ⟨eq,spelling⟩
  · exact Or.inr (by rw [spelling]; exact h)

theorem effect (nd : T.Nodup) (best : Best s T t D)
    (ok : Select D T g) :
    let f := collect T D s t (fun p => tensor g p T)
    f (original D T) = 1 ∧ ∀ v : Word,
      v.length < (original D T).length ∨
        (v.length = (original D T).length ∧ original D T < v) → f v = 0 := by
  constructor
  · have hx : intended D T ∈ trips T D t s (original D T) :=
      trip_iff.mpr (by rw [planned,planned_text]; exact ⟨best.1,List.Subset.refl _,rfl⟩)
    have good : Normal D T (intended D T) := by
      intro e he
      rw [planned_usage _ _ nd,if_pos he]
    unfold collect
    rw [tot_single _ (trips_unique nd D _ _ _) hx,normal_weight ok good]
    intro p mem ne
    by_cases z : tensor g p T = 0
    · exact z
    · rcases (nonzero_path nd best ok (Nat.le_refl _) mem z).2 with h|h
      · exact False.elim (ne h.1)
      · exact False.elim (List.lt_irrefl _ h)
  · intro v le
    apply tot_zero
    intro p mem
    by_cases z : tensor g p T = 0
    · exact z
    · obtain ⟨same,h⟩ := nonzero_path nd best ok (w:=v) (by omega) mem z
      have big : original D T < v := (le.resolve_left (by omega)).2
      rcases h with ⟨_,rfl⟩ | h
      · exact False.elim (List.lt_irrefl _ big)
      · exact False.elim (List.lt_irrefl _ (List.lt_trans big h))

theorem binary_separation {l : List A}
    (nd : T.Nodup) (best : Best s T t D)
    (cover : ∀ e ∈ T, e.dst ∈ l) (hs : s ∈ l)
    (build : ∀ e ∈ T, (D e).Builds e.sym)
    (select : ∀ e ∈ T, (D e).Selects)
    (size : l.length + expense T D ≤ n) : Separates n (original D T) := by
  obtain ⟨g,ok,pick⟩ := choose_local select
  have sum := assembled (unique_nodup l) nd (fun e he => unique_mem.mpr (cover e he))
    build (unique_mem.mpr hs) (Nat.le_trans (Nat.add_le_add_right (unique_size l) _) size)
    pick t
  exact ⟨_,sum,effect nd best ok⟩

variable {C : Layout A} {bs : List (Part A)} {a b : Gate A}

omit [DecidableEq A] in
theorem word_eq {D : Setup (Point A)} {es : Arrows A}
    (same : ∀ e ∈ es, (D e).original = text e) :
    original D es = spell es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (D e).original ++ original D es = text e ++ spell es
    rw [same _ List.mem_cons_self,ih (fun _ h => same _ (List.mem_cons_of_mem _ h))]

theorem gate_separation {D : Setup (Point A)} {l : List (Point A)}
    (chain : Chain C a bs b) (src : (bs.map Part.src).Nodup)
    (dst : (bs.map Part.dst).Nodup)
    (cover : ∀ e ∈ expand C bs, e.dst ∈ l) (hs : Point.door a ∈ l)
    (same : ∀ e ∈ expand C bs, (D e).original = text e)
    (build : ∀ e ∈ expand C bs, (D e).Builds e.sym)
    (select : ∀ e ∈ expand C bs, (D e).Selects)
    (size : l.length + expense (expand C bs) D ≤ n) :
    Separates n (printed bs) := by
  obtain ⟨nd,word,ext⟩ := gate_theorem chain src dst
  have best : Best (.door a) (expand C bs) (.door b) D := by
    refine ⟨ext.1,?_⟩
    intro R walk pm
    rw [word_eq same,word_eq (es:=R) (fun e h => same _ (pm.subset h))]
    exact ext.2 R walk pm
  rw [← word,← word_eq same]
  exact binary_separation nd best cover hs build select size

#print axioms effect
#print axioms binary_separation
#print axioms gate_separation
end MatrixWords.Binary
