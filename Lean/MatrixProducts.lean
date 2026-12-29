import FiniteVertices

/-!
The expansion of an entry in a product of generic matrices. A monomial
is given by an unordered list of labelled edges; its coefficient is
computed by gathering permutations of that list. The individual summands
before gathering are indexed by walks, without multiplicity.
-/
namespace MatrixWords
variable {n q k D : Nat} {a : Nat} {i j : Fin n} {w : Word}
  {A B : Type}

theorem nodup_apply {l : List A} (h : l.Nodup) {f : A → B}
    (inj : ∀ x y, f x = f y → x = y) : (l.map f).Nodup :=
  List.pairwise_map.mpr (h.imp (fun hne eq => hne (inj _ _ eq)))

theorem indices (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    exact ⟨fun h => by
      obtain ⟨x,_,e⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero x e, nodup_apply ih (fun _ _ => Fin.succ_inj.mp)⟩

theorem nodup_join {l : List A} (h : l.Nodup) (f : A → List B)
    (sep : ∀ x y b, b ∈ f x → b ∈ f y → x = y)
    (uniq : ∀ x, (f x).Nodup) : (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨na,h'⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨uniq a,ih h',?_⟩
    intro b hb c hc eq
    subst c
    obtain ⟨y,hy,hy'⟩ := List.mem_flatMap.mp hc
    exact na ((sep a y b hb hy').symm ▸ hy)

abbrev Triples (n : Nat) := List (Edge (Fin n))

/-- The empty product is the identity. Multiplication on the left by
generator a sums over the inner index u. -/
def expand (i j : Fin n) : Word → List (Triples n)
  | [] => if i = j then [[]] else []
  | a::w => (List.finRange n).flatMap fun u =>
      (expand u j w).map (List.cons ⟨i,a,u⟩)

theorem expand_nodup (i j : Fin n) (w : Word) : (expand i j w).Nodup := by
  induction w generalizing i with
  | nil => rw [expand]; split <;> simp
  | cons a w ih =>
    rw [expand]
    apply nodup_join (indices _)
    · intro u v b hu hv
      obtain ⟨xs,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨ys,_,eq⟩ := List.mem_map.mp hv
      exact congrArg Edge.dst (List.cons.inj eq).1.symm
    · intro u
      exact nodup_apply (ih u) (fun _ _ h => (List.cons.inj h).2)

theorem mem_expand {es : Triples n} :
    es ∈ expand i j w ↔ Walk i es j ∧ Letters es = w := by
  induction w generalizing i es with
  | nil =>
    rw [expand]
    constructor
    · split
      · next eq => subst j; simp only [List.mem_singleton] at *; intro h; subst es; exact ⟨.nil _,rfl⟩
      · simp
    · rintro ⟨walk,l⟩
      cases es with
      | nil => cases walk; simp
      | cons e es => simp [Letters] at l
  | cons a w ih =>
    rw [expand,List.mem_flatMap]
    constructor
    · rintro ⟨u,_,hu⟩
      obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hu
      obtain ⟨path,eq⟩ := ih.mp hxs
      exact ⟨.cons rfl path,congrArg (List.cons a) eq⟩
    · rintro ⟨walk,l⟩
      cases walk with
      | nil => simp [Letters] at l
      | @cons x y e es start tail =>
        have h : e.sym = a ∧ Letters es = w := List.cons.inj l
        refine ⟨e.dst,List.mem_finRange _,List.mem_map.mpr
          ⟨es,ih.mpr ⟨tail,h.2⟩,?_⟩⟩
        rw [← start,← h.1]

variable {ms : Triples n}

/-- All paths contributing to one monomial in one entry. -/
def gather (i j : Fin n) (ms : Triples n) (w : Word) : List (Triples n) :=
  (expand i j w).filter (fun es => decide (es.Perm ms))

theorem mem_gather {es : Triples n} :
    es ∈ gather i j ms w ↔ (Walk i es j ∧ Letters es = w) ∧ es.Perm ms := by
  simp [gather,mem_expand]

theorem gather_nodup (i j : Fin n) (ms : Triples n) (w : Word) :
    (gather i j ms w).Nodup :=
  (expand_nodup i j w).filter _

theorem Extremal.unit (h : Extremal i ms j) :
    gather i j ms (Letters ms) = [ms] := by
  have contains : ms ∈ gather i j ms (Letters ms) :=
    mem_gather.mpr ⟨⟨h.1,rfl⟩,.refl _⟩
  have single (es) (he : es ∈ gather i j ms (Letters ms)) : es = ms := by
    obtain ⟨⟨walk,word⟩,per⟩ := mem_gather.mp he
    exact (h.2 es walk per).resolve_right (by rw [word]; exact List.lt_irrefl _)
  have nd := gather_nodup i j ms (Letters ms)
  generalize gather i j ms (Letters ms) = l at *
  cases l with
  | nil => contradiction
  | cons a l =>
    have ha := single a List.mem_cons_self
    subst a
    cases l with
    | nil => rfl
    | cons b l =>
      have hb := single b (by simp)
      subst b
      exact False.elim ((List.nodup_cons.mp nd).1 List.mem_cons_self)

theorem Extremal.zero (h : Extremal i ms j) (lt : Letters ms < w) :
    gather i j ms w = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro es he
  obtain ⟨⟨walk,word⟩,per⟩ := mem_gather.mp he
  subst w
  rcases h.2 es walk per with rfl | less
  · exact List.lt_irrefl _ lt
  · exact List.not_lt.mpr (List.le_iff_lt_or_eq.mpr (Or.inl less)) lt

/-- In the matrix whose columns are words and rows are entry-monomial
pairs, this gives the unitriangular minor over the natural numbers. -/
theorem triangular_minor (hq : 2 ≤ q) (order : q^k ≤ n)
    (size : 4608*D ≤ (k+1)*n) (len : w.length ≤ D) (hw : ∀ a ∈ w, a < q) :
    ∃ (i j : Fin n) (ms : Triples n),
      gather i j ms w = [ms] ∧ ∀ v, w < v → gather i j ms v = [] := by
  obtain ⟨i,j,ms,h,rfl⟩ := matrix_record hq order size len hw
  exact ⟨i,j,ms,h.unit,fun _ lt => h.zero lt⟩

#print axioms expand_nodup
#print axioms mem_expand
#print axioms triangular_minor
end MatrixWords
