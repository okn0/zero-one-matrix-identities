import BinaryEstimates

/-! Integer elimination in decreasing length and then increasing
lexicographic order. The same integer linear combinations work with
coefficients in every commutative ring. -/
namespace MatrixWords.Binary
open Lean.Grind

variable {n q k D : Nat} {L : List Word} {w v u : Word} {T : Series → Prop}

/-- Longer words first. For equal lengths the smaller word leads. -/
def Leads (w v : Word) := v.length < w.length ∨ (v.length=w.length ∧ w ≤ v)

theorem leads_total (w v : Word) : Leads w v ∨ Leads v w := by
  by_cases eq : v.length=w.length
  · rcases List.le_total w v with le|le
    · exact Or.inl (Or.inr ⟨eq,le⟩)
    · exact Or.inr (Or.inr ⟨eq.symm,le⟩)
  · unfold Leads; omega

theorem Leads.trans (h : Leads w v) (g : Leads v u) : Leads w u := by
  rcases h with lt|⟨eq,le⟩
  · left; unfold Leads at g; omega
  rcases g with gt|⟨eq',le'⟩
  · left; omega
  · exact Or.inr ⟨eq'.trans eq,List.le_trans le le'⟩

theorem leading (ne : L ≠ []) : ∃ w ∈ L, ∀ v ∈ L, Leads w v := by
  induction L with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : l=[]
    · subst l
      exact ⟨a,List.mem_cons_self,by simp [Leads]⟩
    obtain ⟨w,hw,small⟩ := ih e
    rcases leads_total a w with h|h
    · exact ⟨a,List.mem_cons_self,List.forall_mem_cons.mpr
        ⟨Or.inr ⟨rfl,List.le_refl _⟩,fun _ hv => h.trans (small _ hv)⟩⟩
    · exact ⟨w,List.mem_cons_of_mem _ hw,List.forall_mem_cons.mpr ⟨h,small⟩⟩

theorem eliminate (unique : L.Nodup)
    (rows : ∀ w ∈ L, ∃ f, Span T f ∧ f w = 1 ∧
      ∀ v, v.length < w.length ∨ (v.length = w.length ∧ w < v) → f v = 0)
    (target : Series) : ∃ g, Span T g ∧ ∀ v ∈ L, g v = target v := by
  suffices H : ∀ d (M : List Word), M ⊆ L → M.Nodup → M.length=d →
      ∃ g, Span T g ∧ ∀ v ∈ M, g v = target v by
    exact H _ L (fun _ h => h) unique rfl
  intro d
  induction d with
  | zero =>
    intro M _ _ e
    have := List.eq_nil_of_length_eq_zero e
    subst M
    exact ⟨_,.zero,by simp⟩
  | succ d ih =>
    intro M sub nd len
    obtain ⟨w,hw,first⟩ := leading (L:=M) (by intro eq; simp [eq] at len)
    obtain ⟨f,sf,one,vanish⟩ := rows _ (sub hw)
    obtain ⟨g,sg,agree⟩ := ih (M.erase w)
      (fun _ h => sub (List.mem_of_mem_erase h)) (nd.erase _)
      (by rw [List.length_erase_of_mem hw,len]; omega)
    refine ⟨_,sg.add (sf.zact (target w - g w)),?_⟩
    intro v hv
    by_cases eq : v=w
    · subst v; simp [plus,one]; omega
    · have z : f v = 0 := by
        apply vanish
        rcases first _ hv with h|⟨h,le⟩
        · exact Or.inl h
        · exact Or.inr ⟨h,(List.le_iff_lt_or_eq.mp le).resolve_right (Ne.symm eq)⟩
      simp only [plus,z,Int.mul_zero,Int.add_zero]
      exact agree v ((List.mem_erase_of_ne eq).mpr hv)

/-- The entire lattice on the chosen coordinates, including the empty word. -/
theorem integral_rows (hq : 2 ≤ q) (order : q^k ≤ n)
    (size : 4096*D ≤ (k+1)*n) (unique : L.Nodup)
    (alphabet : Alphabet q L) (len : Limited D L) (target : Series) :
    ∃ g, Span (Row n) g ∧ ∀ v ∈ L, g v = target v :=
  eliminate unique (fun _ hv =>
    logarithmic_separation hq order size (len _ hv) (alphabet _ hv)) target

#print axioms integral_rows
end MatrixWords.Binary
