import IntervalDevices

/-!
Putting the edge contributions in a single tuple of matrices.
For a fixed source and letter, direct edges must have distinct targets.
All other edges use their own lists of auxiliary positions.
-/
namespace MatrixWords.Binary
variable {A : Type} {l r : List A} {V : List Series}
  {es : List (Edge A)} {D : Edge A → Device} {x : Edge A → Nat → Int}
  {F : A → Series} {Y : Edge A → Series} {a : Nat} {s : A}

theorem draw_blocks (l : List A) (U : A → List Series) (g : A → Series)
    (given : ∀ a ∈ l, Draw (U a) (g a)) :
    Draw (l.flatMap U) (fun w => total (fun i => g i w) l) := by
  induction l with
  | nil => exact .zero _
  | cons a l ih =>
    exact (given a List.mem_cons_self).add
      (ih (fun _ h => given _ (List.mem_cons_of_mem _ h)))

theorem length_blocks (l : List A) (U : A → List Series) (c : A → Nat)
    (given : ∀ a ∈ l, (U a).length ≤ c a) :
    (l.flatMap U).length ≤ (l.map c).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (given a List.mem_cons_self)
      (ih (fun _ h => given _ (List.mem_cons_of_mem _ h)))

theorem assign_blocks (build : ∀ e ∈ es, D e |>.Builds e.sym)
    (legal : ∀ e ∈ es, (D e).legal (x e))
    (mem : ∀ e ∈ es, F e.dst ∈ V)
    (eq : ∀ e ∈ es, Y e = (D e).applyTo (x e) (F e.dst)) :
    ∃ (flag : Edge A → Bool) (U : Edge A → List Series), ∀ e ∈ es,
      (U e).length ≤ (D e).budget ∧ Aux V (U e) ∧
      (if flag e then Y e = delay [e.sym] (F e.dst) else Good (U e) (Y e)) := by
  classical
  have at_edge (e : Edge A) : ∃ b, ∃ W : List Series, e ∈ es →
      W.length ≤ (D e).budget ∧ Aux V W ∧
      (if (b : Bool) then Y e = delay [e.sym] (F e.dst) else Good W (Y e)) := by
    by_cases he : e ∈ es
    · rcases build e he (x e) (legal e he) V _ (mem e he) with direct|installed
      · exact ⟨true,[],fun _ => ⟨Nat.zero_le _,Aux.empty _,(eq _ he).trans direct⟩⟩
      · obtain ⟨W,budget,ok,good⟩ := installed
        rw [← eq _ he] at good
        exact ⟨false,W,fun _ => ⟨budget,ok,good⟩⟩
    · exact ⟨false,[],fun h => False.elim (he h)⟩
  obtain ⟨flag,next⟩ := Classical.axiomOfChoice at_edge
  obtain ⟨U,ok⟩ := Classical.axiomOfChoice next
  exact ⟨flag,U,ok⟩

variable [DecidableEq A]

theorem same_set (nl : l.Nodup) (nr : r.Nodup) (h : ∀ i, i ∈ l ↔ i ∈ r) :
    l.Perm r := by
  apply List.perm_iff_count.mpr
  intro i
  simp only [nl.count,nr.count,h]

def goes (flag : Edge A → Bool) (s : A) (a : Nat) (e : Edge A) : Bool :=
  decide (e.src=s ∧ e.sym=a) && flag e

theorem draw_direct (nl : l.Nodup) (ne : es.Nodup)
    (cover : ∀ e ∈ es, e.dst ∈ l)
    (flag : Edge A → Bool) (s : A) (a : Nat) (F : A → Series) :
    Draw (l.map F) (fun w =>
      total (fun e => if goes flag s a e then F e.dst w else 0) es) := by
  let filt := es.filter (goes flag s a)
  let sel := filt.map Edge.dst
  have same (u : A) : u ∈ sel → u ∈ l := by
    intro hu
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
    exact cover _ (List.mem_filter.mp he).1
  have nd : sel.Nodup := by
    apply List.pairwise_map.mpr
    have h : filt.Nodup := ne.sublist List.filter_sublist
    apply List.Pairwise.imp_of_mem _ h
    intro e f he hf diff eq
    have e1 : e.src = s ∧ e.sym = a :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp he).2).1
    have e2 : f.src = s ∧ f.sym = a :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hf).2).1
    apply diff
    cases e; cases f
    simp only at *
    grind
  let order := l.filter (fun u => decide (u ∈ sel))
  have pm : sel.Perm order :=
    same_set nd (nl.sublist List.filter_sublist)
      (fun i => by simp only [order,List.mem_filter,decide_eq_true_eq]; exact
        ⟨fun h => ⟨same i h,h⟩,fun h => h.2⟩)
  refine ⟨order.map F,List.filter_sublist.map _,?_⟩
  funext w
  rw [merge,tot_map,← tot_perm _ pm]
  unfold sel filt
  rw [tot_map,tot_filter]

def Responds (F : A → Series) (es : List (Edge A)) (Y : Edge A → Series) :=
  ∀ s a w, F s (a::w) = total (fun e => if e.src = s then Y e (a::w) else 0) es

theorem wiring (nl : l.Nodup) (ne : es.Nodup)
    (cover : ∀ e ∈ es, e.dst ∈ l) (starts : Responds F es Y)
    (flag : Edge A → Bool) (U : Edge A → List Series)
    (valid : ∀ e ∈ es, Aux (l.map F) (U e) ∧
      (if flag e then Y e = delay [e.sym] (F e.dst) else Good (U e) (Y e))) :
    Closed (l.map F ++ es.flatMap U) := by
  intro g hg
  rcases List.mem_append.mp hg with mem|aux
  · obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
    intro a
    let priv := fun e w => if (e : Edge A).src = s ∧ flag e = false
                         then Y e (a::w) else 0
    have draws : Draw (es.flatMap U) (fun w => total (fun e => priv e w) es) := by
      apply draw_blocks es U priv
      intro e he
      by_cases used : e.src = s ∧ flag e = false
      · have ok := (valid e he).2
        simp only [used.2,Bool.false_eq_true,if_false] at ok
        simp [priv,used]
        exact ok a
      · have empty : priv e = silent := by funext w; simp [priv,used,silent,originVec]
        rw [empty]
        exact .zero _
    have both := (draw_direct nl ne cover flag s a F).add draws
    refine Eq.mpr (congrArg (Draw _) ?_) both
    funext w
    simp only [shift,plus,starts s a w,← tot_add]
    apply tot_congr
    intro e he
    have ok := (valid e he).2
    by_cases src : e.src = s
    · cases h : flag e with
      | false => simp [goes,priv,h,src]
      | true =>
        simp only [h,if_true] at ok
        by_cases eq : e.sym = a
        · simp [goes,priv,h,src,ok,eq]
        · simp [goes,priv,h,src,ok,eq,Ne.symm eq]
    · simp [goes,priv,src]
  · exact Aux.join es U (fun e he => (valid e he).1) g aux

def expense (es : List (Edge A)) (D : Edge A → Device) :=
  (es.map (fun e => (D e).budget)).sum

theorem realize_network {n : Nat}
    (nl : l.Nodup) (ne : es.Nodup) (cover : ∀ e ∈ es, e.dst ∈ l)
    (build : ∀ e ∈ es, D e |>.Builds e.sym)
    (legal : ∀ e ∈ es, (D e).legal (x e))
    (starts : Responds F es (fun e => (D e).applyTo (x e) (F e.dst)))
    (hs : s ∈ l) (size : l.length + expense es D ≤ n) :
    Span (Row n) (F s) := by
  obtain ⟨flag,U,h⟩ := assign_blocks build legal
    (V:=l.map F) (fun _ he => List.mem_map_of_mem (cover _ he))
    (Y:=fun e => (D e).applyTo (x e) (F e.dst)) (fun _ _ => rfl)
  have ok := wiring nl ne cover starts flag U (fun _ he => (h _ he).2)
  apply realize ok (List.mem_append_left _ (List.mem_map_of_mem hs))
  rw [List.length_append,List.length_map]
  exact Nat.le_trans (Nat.add_le_add_left
    (length_blocks es U _ (fun _ he => (h _ he).1)) _) size

#print axioms draw_direct
#print axioms wiring
#print axioms realize_network
end MatrixWords.Binary
