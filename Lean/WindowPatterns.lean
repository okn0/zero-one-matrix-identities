import MovableCuts

/-! The finite set of short-gap patterns and a fixed decreasing order
of their legal right offsets. The list of admissible suffix endings
is constructed before the left offset is chosen. -/
namespace MatrixWords
variable {f : Tape} {p q m l r a b i j : Nat} {w : Word}

def pattern (f : Tape) (p l r : Nat) := clip f (l-p) (r+3*p)

def variant (p : Nat) (w : Word) (s : Nat) : Word :=
  (w.drop (w.length-3*p-s)).take (3*p)

def variants (p : Nat) (w : Word) : Table :=
  (List.range p).map fun s => w.take (w.length-3*p-s)

@[simp] theorem variants_length (p : Nat) (w : Word) :
    (variants p w).length = p := by simp [variants]

theorem pattern_len (f : Tape) (hl : p ≤ l) (hr : l ≤ r) :
    (pattern f p l r).length = r-l+4*p := by
  simp only [pattern,clip_len]; omega

theorem variant_eq (f : Tape) (hl : p ≤ l) (hr : l ≤ r)
    (hi : i < p) : variant p (pattern f p l r) i = optionWord f p r i := by
  rw [variant,pattern_len f hl hr]
  unfold pattern optionWord
  rw [show r-l+4*p-3*p-i = r-i-(l-p) by omega,
    clip_drop f (by omega) (by omega)]
  have := clip_take f (show r-i ≤ r-i+3*p by omega)
    (show r-i+3*p ≤ r+3*p by omega)
  simpa only [Nat.add_sub_cancel_left] using this

theorem pattern_covers (hl : p ≤ l) (hr : l ≤ r)
    (hi : i < p) (hx : l-p ≤ a) (hy : a ≤ r-i) :
    occurs (variants p (pattern f p l r)) (clip f a (r-i)) := by
  apply clip_occurs hx hy
  apply List.mem_map.mpr
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  rw [pattern_len f hl hr, show r-l+4*p-3*p-i = r-i-(l-p) by omega]
  exact clip_take f (by omega) (by omega)

def orderOf (p : Nat) (w : Word) : List Nat :=
  (List.range p).mergeSort (fun i j => decide (variant p w j ≤ variant p w i))

def offset (p : Nat) (w : Word) (t : Nat) : Nat :=
  (orderOf p w).getD (t%p) 0

theorem offset_spec (hp : 0 < p) (w : Word) (i : Nat) :
    ∃ h : i%p < (orderOf p w).length, offset p w i = (orderOf p w)[i%p]'h := by
  have lt : i%p < (orderOf p w).length := by
    simpa [orderOf] using Nat.mod_lt i hp
  exact ⟨lt,by simp [offset,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]⟩

theorem offset_lt (hp : 0 < p) (w : Word) (i : Nat) : offset p w i < p := by
  obtain ⟨h,e⟩ := offset_spec hp w i
  rw [e]
  exact List.mem_range.mp (List.mem_mergeSort.mp (List.getElem_mem h))

theorem offset_order (hp : 0 < p) (w : Word)
    (hi : i < j) (eq : i/p = j/p) :
    offset p w i ≠ offset p w j ∧
    variant p w (offset p w j) ≤ variant p w (offset p w i) := by
  have mi := Nat.div_add_mod i p
  rw [eq] at mi
  have mj := Nat.div_add_mod j p
  have hij : i%p < j%p := by omega
  have ht : (orderOf p w).Pairwise (fun a b => variant p w b ≤ variant p w a) := by
    let cmp := fun x y => decide (variant p w y ≤ variant p w x)
    have h1 : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
      simp only [cmp,decide_eq_true_eq]
      grind
    have h2 : ∀ a b, (cmp a b || cmp b a) = true := by
      simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
      exact fun a b => List.le_total _ _
    simpa only [cmp,orderOf,decide_eq_true_eq] using List.pairwise_mergeSort h1 h2 (List.range p)
  have nd : (orderOf p w).Nodup :=
    (List.mergeSort_perm _ _).symm.nodup List.nodup_range
  obtain ⟨si,ei⟩ := offset_spec hp w i
  obtain ⟨sj,ej⟩ := offset_spec hp w j
  rw [ei,ej]
  exact ⟨List.pairwise_iff_getElem.mp nd _ _ si sj hij,
    List.pairwise_iff_getElem.mp ht _ _ si sj hij⟩

theorem offset_strict (hl : p ≤ l) (hr : l ≤ r) (hp : 0 < p)
    (hard : Hard f p r) (hi : i < j) (eq : i/p = j/p) :
    variant p (pattern f p l r) (offset p (pattern f p l r) j) <
    variant p (pattern f p l r) (offset p (pattern f p l r) i) := by
  obtain ⟨ne,le⟩ := offset_order hp (pattern f p l r) hi eq
  rcases List.le_iff_lt_or_eq.mp le with lt | he
  · exact lt
  rw [variant_eq f hl hr (offset_lt hp _ _),
      variant_eq f hl hr (offset_lt hp _ _)] at he
  exact False.elim (ne (option_injective (by omega) hard
    (offset_lt hp _ i) (offset_lt hp _ j) he.symm))

/-- Enumeration with an elementary size bound. -/
def words (q : Nat) : Nat → List Word
  | 0 => [[]]
  | n+1 => [] :: (List.range q).flatMap (fun a => (words q n).map (List.cons a))

theorem flat_size {A B : Type} (l : List A) (g : A → List B)
    (bound : ∀ a ∈ l, (g a).length ≤ m) : (l.flatMap g).length ≤ l.length*m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have top := bound a List.mem_cons_self
    have sub := ih (fun u hu => bound u (List.mem_cons_of_mem _ hu))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem words_bound (q m : Nat) : (words q m).length ≤ (q+1)^m := by
  induction m with
  | zero => simp [words]
  | succ m ih =>
    have hs := flat_size (List.range q) (fun a => (words q m).map (List.cons a))
      (m:=(q+1)^m) (fun _ _ => by simpa using ih)
    rw [List.length_range] at hs
    rw [words,List.length_cons,Nat.pow_succ,Nat.mul_succ,Nat.mul_comm _ q]
    have pos : 0 < (q+1)^m := Nat.pow_pos (by omega)
    omega

theorem words_complete {w : Word} (len : w.length ≤ m) (h : ∀ x ∈ w, x < q) :
    w ∈ words q m := by
  induction m generalizing w with
  | zero =>
    have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [words,hw]
  | succ m ih =>
    rw [words]
    cases w with
    | nil => exact List.mem_cons_self
    | cons a s =>
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      rw [List.length_cons] at len
      exact ⟨a,List.mem_range.mpr (h a List.mem_cons_self),
        List.mem_map.mpr ⟨s, ih (by omega) (fun b hb => h b (List.mem_cons_of_mem _ hb)),rfl⟩⟩

def unique {A : Type} [DecidableEq A] : List A → List A
  | [] => []
  | a :: xs => if a ∈ xs then unique xs else a :: unique xs

@[simp] theorem unique_mem {A : Type} [DecidableEq A] {x : A} {l : List A} :
    x ∈ unique l ↔ x ∈ l := by
  induction l with
  | nil => simp [unique]
  | cons a l ih =>
    rw [unique]
    split <;> simp only [List.mem_cons,ih] <;> grind

theorem unique_size {A : Type} [DecidableEq A] (l : List A) :
    (unique l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [unique]
    split <;> simp only [List.length_cons] <;> omega

theorem unique_nodup {A : Type} [DecidableEq A] (l : List A) :
    (unique l).Nodup := by
  induction l with
  | nil => simp [unique]
  | cons a l ih =>
    rw [unique]
    split <;> simp_all

def rawPatterns (p q : Nat) : List Word :=
  (words q (12*p)).flatMap fun a =>
    (words q p).flatMap fun u =>
      (List.range (p*p+1)).flatMap fun n =>
        (words q (12*p)).map fun b => a ++ copies u n ++ b

def allPatterns (p q : Nat) : List Word :=
  unique ((rawPatterns p q).filter (fun w => decide (w.length ≤ p*p+4*p)))

theorem universe_nodup (p q : Nat) : (allPatterns p q).Nodup := unique_nodup _

theorem universe_small (hw : w ∈ allPatterns p q) : w.length ≤ p*p+4*p := by
  exact of_decide_eq_true (List.mem_filter.mp (unique_mem.mp hw)).2

theorem universe_size (p q : Nat) :
    (allPatterns p q).length ≤ (q+1)^(25*p)*(p*p+1) := by
  unfold allPatterns
  apply Nat.le_trans (unique_size _)
  apply Nat.le_trans (List.length_filter_le _ _)
  have sizes : (q+1)^(25*p)*(p*p+1) =
      (q+1)^(12*p) * ((q+1)^p * ((p*p+1)*(q+1)^(12*p))) := by
    rw [show 25*p=12*p+(p+12*p) by omega,Nat.pow_add,Nat.pow_add]
    ac_rfl
  rw [sizes]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (words_bound q (12*p)))
  apply flat_size
  intro a _
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (words_bound q p))
  apply flat_size
  intro u _
  apply Nat.le_trans _ (Nat.mul_le_mul_right ((q+1)^(12*p)) (Nat.le_of_eq (List.length_range (n:=p*p+1))))
  apply flat_size
  intro n _
  rw [List.length_map]
  exact words_bound q _

theorem pattern_mem (g : Gap f p m l r) (hp : 2 ≤ p) (h : Bounded f q)
    (hl : p ≤ l) (size : r-l ≤ p*p) : pattern f p l r ∈ allPatterns p q := by
  have hr := g.sep
  obtain ⟨b,c,n,v,hb,bc,cr,cl,_,hv,hn,hv',mid⟩ := split_gap g hp
  have left : clip f (l-p) b ∈ words q (12*p) :=
    words_complete (by rw [clip_len]; omega) (fun _ he => clip_bdd h he)
  have right : clip f c (r+3*p) ∈ words q (12*p) :=
    words_complete (by rw [clip_len]; omega) (fun _ he => clip_bdd h he)
  have hvq : v ∈ words q p := by
    apply words_complete hv
    intro x hx
    obtain ⟨i,rfl⟩ := hv' x hx
    exact h i
  apply unique_mem.mpr
  apply List.mem_filter.mpr
  refine ⟨?_, decide_eq_true (by rw [pattern_len f hl (by omega)]; omega)⟩
  apply List.mem_flatMap.mpr
  refine ⟨_,left,List.mem_flatMap.mpr ⟨_,hvq,List.mem_flatMap.mpr
    ⟨n,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨_,right,?_⟩⟩⟩⟩
  unfold pattern
  rw [← mid,← clip_split f (show l-p ≤ b by omega) bc,
    ← clip_split f (show l-p ≤ c by omega) (show c ≤ r+3*p by omega)]

#print axioms pattern_mem
#print axioms offset_strict
#print axioms universe_size

end MatrixWords
