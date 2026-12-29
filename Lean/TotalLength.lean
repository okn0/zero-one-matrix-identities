import IntegralAssembly

/-!
Global length accounting. If a weighted trip survives and its spelling
is short enough, it traverses every edge exactly once, with exactly
its prescribed number of turns. All the factors are then one.
-/
namespace MatrixWords.Binary

variable {A : Type} [DecidableEq A] {s t : A} {T : List (Edge A)}
  {D : Setup A} {x : Params A} {p : Trip A} {w : Word} {e : Edge A}
  {r : Nat} {g : Edge A → List Nat → Int}

def debt (D : Setup A) (p : Trip A) (T : List (Edge A)) :=
  (T.map (fun e => (D e).cost (visits e p))).sum

def original (D : Setup A) (T : List (Edge A)) :=
  T.flatMap (fun e => (D e).original)

def intended (D : Setup A) (T : List (Edge A)) : Trip A :=
  T.map (fun e => (e,(D e).goal))

def Normal (D : Setup A) (T : List (Edge A)) (p : Trip A) :=
  ∀ e ∈ T, visits e p = [(D e).goal]

def Select (D : Setup A) (T : List (Edge A)) (g : Edge A → List Nat → Int) :=
  ∀ e ∈ T, ∀ l, (D e).cost l ≤ (D e).original.length →
    g e l = if l=[(D e).goal] then 1 else 0

theorem choose_local (h : ∀ e ∈ T, (D e).Selects) :
    ∃ g, Select D T g ∧ ∀ e ∈ T, Span (D e).policy (g e) := by
  have exists_one (e : Edge A) : ∃ u : List Nat → Int, e ∈ T →
      Span (D e).policy u ∧ ∀ l, (D e).cost l ≤ (D e).original.length →
        u l = if l=[(D e).goal] then 1 else 0 := by
    by_cases he : e ∈ T
    · obtain ⟨f,span,eq⟩ := h e he
      exact ⟨f,fun _ => ⟨span,eq⟩⟩
    · exact ⟨fun _ => 0,fun he' => False.elim (he he')⟩
  obtain ⟨g,hg⟩ := Classical.axiomOfChoice exists_one
  exact ⟨g,fun _ he => (hg _ he).2,fun _ he => (hg _ he).1⟩

@[simp] theorem debt_cons (D : Setup A) (p : Trip A) (e : Edge A) (T : List (Edge A)) :
    debt D p (e::T) = (D e).cost (visits e p) + debt D p T := by simp [debt]

theorem debt_step (D : Setup A) (T : List (Edge A)) (nd : T.Nodup)
    (e : Edge A) (r : Nat) (p : Trip A) :
    debt D ((e,r)::p) T =
      (if e ∈ T then ((D e).spelling r).length else 0) + debt D p T := by
  induction T with
  | nil => simp [debt]
  | cons a T ih =>
    obtain ⟨skip,nd'⟩ := List.nodup_cons.mp nd
    rw [debt_cons,debt_cons,ih nd',visits]
    by_cases eq : e = a
    · subst a; simp [skip,Nat.add_assoc]
    · simp only [if_false,List.mem_cons,eq,false_or]
      omega

theorem charged (D : Setup A) (nd : T.Nodup) (sub : p.map Prod.fst ⊆ T) :
    debt D p T = (issued D p).length := by
  induction p with
  | nil =>
    clear sub nd
    induction T with
    | nil => rfl
    | cons a T ih =>
      rw [debt_cons,visits,ih]
      simp [Device.cost,bill]
  | cons u p ih =>
    obtain ⟨e,r⟩ := u
    have he : e ∈ T := sub List.mem_cons_self
    rw [debt_step _ _ nd,if_pos he,ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
    simp only [issued,List.flatMap_cons,List.length_append]

theorem surviving (ok : Select D T g) (sig : tensor g p T ≠ 0) :
    (original D T).length ≤ debt D p T ∧
    (debt D p T = (original D T).length → Normal D T p) := by
  induction T with
  | nil => exact ⟨Nat.le_refl _,fun _ _ h => False.elim (List.not_mem_nil h)⟩
  | cons e T ih =>
    rw [tensor] at sig
    have a : g e (visits e p) ≠ 0 := fun h => sig (by rw [h,Int.zero_mul])
    have b : tensor g p T ≠ 0 := fun h => sig (by rw [h,Int.mul_zero])
    have loc : (D e).cost (visits e p) ≤ (D e).original.length →
        visits e p = [(D e).goal] := by
      intro le
      rw [ok _ List.mem_cons_self _ le] at a
      split at a
      · assumption
      · contradiction
    have first : (D e).original.length ≤ (D e).cost (visits e p) := by
      by_cases le : (D e).cost (visits e p) ≤ (D e).original.length
      · rw [loc le,Device.fixed_cost]
        exact Nat.le_refl _
      · omega
    obtain ⟨later,force⟩ := ih (fun _ h => ok _ (List.mem_cons_of_mem _ h)) b
    rw [debt_cons,show original D (e::T) = (D e).original ++ original D T from
      List.flatMap_cons,List.length_append]
    refine ⟨by omega,fun eq => List.forall_mem_cons.mpr ⟨loc (by omega),?_⟩⟩
    exact force (by omega)

theorem normal_weight (ok : Select D T g) (good : Normal D T p) : tensor g p T = 1 := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [tensor,good _ List.mem_cons_self,ok _ List.mem_cons_self _
      (Nat.le_of_eq (Device.fixed_cost _)),if_pos rfl,Int.one_mul]
    exact ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))
      (fun _ h => good _ (List.mem_cons_of_mem _ h))

theorem count_visits (e : Edge A) (p : Trip A) :
    (visits e p).length = (p.map Prod.fst).count e := by
  induction p with
  | nil => simp [visits]
  | cons u p ih =>
    obtain ⟨f,r⟩ := u
    by_cases eq : f=e
    · subst f; simp [visits,ih]
    · simp [visits,eq,ih,List.count_cons_of_ne]

theorem normal_perm (nd : T.Nodup) (sub : p.map Prod.fst ⊆ T)
    (good : Normal D T p) : (p.map Prod.fst).Perm T := by
  apply List.perm_iff_count.mpr
  intro e
  rw [nd.count]
  by_cases h : e ∈ T
  · rw [if_pos h,← count_visits,good _ h]; rfl
  · rw [if_neg h]
    exact List.count_eq_zero.mpr (fun he => h (sub he))

theorem visit_mem {r : Nat} (h : (e,r) ∈ p) : r ∈ visits e p := by
  induction p with
  | nil => contradiction
  | cons u p ih =>
    obtain ⟨f,b⟩ := u
    rw [visits]
    rcases List.mem_cons.mp h with eq|hr
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simp
    · split
      · exact List.mem_cons_of_mem _ (ih hr)
      · exact ih hr

theorem normal_trip (sub : p.map Prod.fst ⊆ T) (good : Normal D T p) :
    p = intended D (p.map Prod.fst) := by
  simp only [intended,List.map_map]
  refine Eq.trans (List.map_id p).symm (List.map_congr_left ?_)
  rintro ⟨e,r⟩ h
  have he : e ∈ T := sub (List.mem_map_of_mem h)
  have hr := visit_mem h
  rw [good _ he] at hr
  obtain rfl := List.mem_singleton.mp hr
  rfl

omit [DecidableEq A] in
@[simp] theorem planned (D : Setup A) (T : List (Edge A)) :
    (intended D T).map Prod.fst = T := by simp [intended,Function.comp_def]

omit [DecidableEq A] in
@[simp] theorem planned_text (D : Setup A) (T : List (Edge A)) :
    issued D (intended D T) = original D T := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    change (D e).original ++ issued D (intended D T) = (D e).original ++ original D T
    rw [ih]

theorem planned_usage (D : Setup A) (T : List (Edge A)) (nd : T.Nodup) (e : Edge A) :
    visits e (intended D T) = if e ∈ T then [(D e).goal] else [] := by
  induction T with
  | nil => simp [visits,intended]
  | cons f T ih =>
    obtain ⟨outside,nd'⟩ := List.nodup_cons.mp nd
    change visits e ((f,(D f).goal)::intended D T) = _
    rw [visits,ih nd']
    by_cases eq : f=e
    · subst f; simp [outside]
    · simp [eq,Ne.symm eq]

#print axioms charged
#print axioms surviving
#print axioms normal_trip
#print axioms normal_perm
end MatrixWords.Binary
