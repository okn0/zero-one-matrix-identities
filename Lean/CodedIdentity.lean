import StandardEvaluation

/-! Encode 2n distinct arguments of the standard polynomial by equal
length blocks. The coefficient on their original concatenation is one.
The conclusion is an actual polynomial on an explicit list of words. -/
namespace MatrixWords.AL

variable {n q m k D : Nat} {x y w : Word} {l r : List Word}
  {f g : Word → Int}

/-- All words of length exactly m. -/
def blocks (q : Nat) : Nat → List Word
  | 0 => [[]]
  | m+1 => (List.range q).flatMap (fun a => (blocks q m).map (a :: ·))

@[simp] theorem block_length (q m : Nat) : (blocks q m).length = q^m := by
  induction m with
  | zero => simp [blocks]
  | succ m ih =>
    rw [blocks,List.length_flatMap]
    simp only [List.length_map,ih,List.map_const',List.sum_replicate_nat,
      List.length_range,Nat.pow_succ]
    ac_rfl

theorem block_unique (q m : Nat) : (blocks q m).Nodup := by
  induction m with
  | zero => simp [blocks]
  | succ m ih =>
    rw [blocks]
    apply nodup_join List.nodup_range
    · intro a b w ha hb
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,he⟩ := List.mem_map.mp hb
      exact (List.cons.inj he).1.symm
    · exact fun _ => nodup_apply ih (fun _ _ he => (List.cons.inj he).2)

theorem block_mem : w ∈ blocks q m ↔ w.length=m ∧ ∀ a ∈ w, a < q := by
  induction m generalizing w with
  | zero =>
    cases w <;> simp [blocks]
  | succ m ih =>
    cases w with
    | nil => simp [blocks]
    | cons a u =>
      simp only [blocks,List.mem_flatMap,List.mem_range,List.mem_map,List.cons.injEq,
        List.length_cons,Nat.succ.injEq,List.forall_mem_cons]
      constructor
      · rintro ⟨b,hb,v,hv,rfl,rfl⟩
        exact ⟨(ih.mp hv).1,hb,(ih.mp hv).2⟩
      · rintro ⟨e,hb,hv⟩
        exact ⟨a,hb,u,ih.mpr ⟨e,hv⟩,rfl,rfl⟩

theorem flat_mem (h : l ⊆ blocks q m) : l.flatten ∈ blocks q (l.length*m) := by
  induction l with
  | nil => simp [blocks]
  | cons a l ih =>
    have head := block_mem.mp (h List.mem_cons_self)
    have tail := block_mem.mp (ih (fun _ he => h (List.mem_cons_of_mem _ he)))
    rw [block_mem,List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
    refine ⟨by omega,?_⟩
    intro b hb
    exact (List.mem_append.mp hb).elim (head.2 b) (tail.2 b)

theorem alt_agree (h : ∀ s, l.Perm s → f s.flatten = g s.flatten) :
    alternating l.length l f = alternating l.length l g := by
  suffices H : ∀ k (u : List Word) (F G : Word → Int), u.length=k →
      (∀ s, u.Perm s → F s.flatten = G s.flatten) →
      alternating k u F = alternating k u G by exact H _ _ _ _ rfl h
  intro k
  induction k with
  | zero =>
    intro u F G len e
    have := List.eq_nil_of_length_eq_zero len
    subst u; exact e [] (.refl _)
  | succ k ih =>
    intro u F G len e
    rw [alternating,alternating]
    apply pick_agree
    intro a s pe
    apply ih
    · have hl := pe.length_eq
      rw [List.length_cons] at hl
      omega
    · intro t ht
      simpa only [List.flatten_cons] using e (a::t) (pe.trans (ht.cons _))

theorem alt_zero (k : Nat) (l : List Word) : alternating k l (fun _ => 0) = 0 := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [alternating]
    exact pick_vanish _ _ (fun _ s _ => ih s)

theorem alt_first {F : Word → Int} (only : ∀ a ∈ l, ∀ v, F (a++v) = 0) :
    alternating (l.length+1) (x::l) F =
      alternating l.length l (fun v => F (x++v)) := by
  rw [alternating,pick]
  have z : pick l (fun a s => alternating l.length (x::s) (fun v => F (a++v))) = 0 := by
    apply pick_vanish
    intro a s e
    have eq : (fun v => F (a++v)) = fun _ => 0 :=
      funext (only a (e.mem_iff.mpr List.mem_cons_self))
    rw [eq,alt_zero]
  rw [z,Int.sub_zero]

def signs (l : List Word) (w : Word) : Int :=
  alternating l.length l (fun v => if v=w then 1 else 0)

theorem first_sign (nd : l.Nodup) (h : ∀ a ∈ l, a.length=m) :
    signs l l.flatten = 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨len,tail⟩ := List.forall_mem_cons.mp h
    rw [signs,List.length_cons,alt_first,List.flatten_cons]
    · simpa only [signs,List.append_cancel_left_eq] using ih (List.nodup_cons.mp nd).2 tail
    · intro a ha v
      apply if_neg
      rw [List.flatten_cons]
      intro he
      have eq := congrArg (List.take m) he
      rw [List.take_append_of_le_length (Nat.le_of_eq (tail a ha).symm),
        List.take_append_of_le_length (Nat.le_of_eq len.symm)] at eq
      have ea : (List.take m a) = a := by rw [← tail a ha,List.take_length]
      have ex : (List.take m x) = x := by rw [← len,List.take_length]
      rw [ea,ex] at eq
      exact (List.nodup_cons.mp nd).1 (eq ▸ ha)

theorem alt_evaluate (X : Family n Int) (i j : Fin n)
    (h : l ⊆ blocks q m) :
    alternating l.length l (fun w => matrixWord X w i j) =
    evaluate (blocks q (l.length*m)) (signs l) X i j := by
  let V := blocks q (l.length*m)
  let g (v w : Word) := matrixWord X v i j * (if w=v then 1 else 0)
  have eq : alternating l.length l (fun w => matrixWord X w i j) =
      alternating l.length l (fun w => total (fun v => g v w) V) := by
    apply alt_agree
    intro s p
    have mem : s.flatten ∈ V := by
      unfold V
      rw [p.length_eq]
      exact flat_mem (fun _ hs => h (p.mem_iff.mpr hs))
    rw [tot_single _ (block_unique _ _) mem]
    · simp [g]
    · intro v _ ne
      simp [g,Ne.symm ne]
  rw [eq,alt_total _ _ _ g,evaluate]
  apply tot_congr
  intro v _
  unfold g signs
  rw [alt_scale,Int.mul_comm]

theorem coded_identity (h : l ⊆ blocks q m) (size : l.length=2*n) :
    ScalarIdentity n (blocks q (2*n*m)) (signs l) := by
  intro X i j
  have e := alt_evaluate X i j h
  rw [size,standard_identity] at e
  exact e.symm

theorem upper_integer (cap : 2*n ≤ q^m) :
    ∃ c : Word → Int, ScalarIdentity n (blocks q (2*n*m)) c ∧
      ∃ w ∈ blocks q (2*n*m), c w = 1 := by
  let l := (blocks q m).take (2*n)
  have sub : l ⊆ blocks q m := fun _ ha => List.mem_of_mem_take ha
  have size : l.length=2*n := by simp only [l,List.length_take,block_length,Nat.min_eq_left cap]
  have nd : l.Nodup := List.Nodup.sublist (List.take_sublist _ _) (block_unique _ _)
  have first := flat_mem sub
  rw [size] at first
  exact ⟨_,coded_identity sub size,l.flatten,first,
    first_sign nd (fun _ ha => (block_mem.mp (sub ha)).1)⟩

#print axioms first_sign
#print axioms upper_integer
end MatrixWords.AL
