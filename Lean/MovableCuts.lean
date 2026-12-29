import PrivateCircuits

/-! Windows, movable cuts and bounded descriptions of long gaps.
All intervals are half open and all positions start at zero. -/
namespace MatrixWords

abbrev Tape := Nat → Nat
def clip (f : Tape) (l r : Nat) : Word :=
  (List.range (r-l)).map (fun i => f (l+i))

variable {f : Tape} {p q m l r a b c h : Nat}

@[simp] theorem clip_len (f : Tape) (l r : Nat) :
    (clip f l r).length = r-l := by simp [clip]

@[simp] theorem clip_self (f : Tape) (l : Nat) : clip f l l = [] := by simp [clip]

theorem clip_get {i : Nat} (hi : i < (clip f l r).length) :
    (clip f l r)[i] = f (l+i) := by simp [clip]

theorem clip_split (f : Tape) (ha : l ≤ a) (hr : a ≤ r) :
    clip f l r = clip f l a ++ clip f a r := by
  apply List.ext_getElem
  · simp; omega
  intro i hu hv
  rw [clip_get]
  by_cases hi : i < (clip f l a).length
  · rw [List.getElem_append_left hi, clip_get]
  · rw [List.getElem_append_right (Nat.le_of_not_gt hi),clip_get]
    congr 1
    simp at hi ⊢
    omega

theorem clip_head (h : l < r) :
    clip f l r = f l :: clip f (l+1) r := by
  rw [clip_split f (Nat.le_succ l) h]
  simp [clip, Nat.add_sub_cancel_left,List.range_succ]

theorem clip_take (f : Tape) (hl : l ≤ b) (hr : b ≤ r) :
    (clip f l r).take (b-l) = clip f l b := by
  rw [clip_split f hl hr]
  exact (show (clip f l b ++ clip f b r).take (b-l) = _ by
    rw [← clip_len f l b, List.take_left])

theorem clip_drop (f : Tape) (hl : l ≤ b) (hr : b ≤ r) :
    (clip f l r).drop (b-l) = clip f b r := by
  rw [clip_split f hl hr, ← clip_len f l b, List.drop_left]

theorem clip_occurs {T : Table} (hl : l ≤ b) (hr : b ≤ r)
    (mem : clip f l r ∈ T) : occurs T (clip f b r) := by
  refine ⟨_, mem, by simp; omega, ?_⟩
  rw [ending,clip_len,clip_len, show r-l-(r-b) = b-l by omega, clip_drop f hl hr]

def tape (w : Word) : Tape := fun i => w.getD i 0

theorem tape_clip (w : Word) : clip (tape w) 0 w.length = w := by
  apply List.ext_getElem (by simp)
  intro i hi hw
  rw [clip_get,Nat.zero_add]
  simp [tape, List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hw]

def Bounded (f : Tape) (q : Nat) := ∀ i, f i < q

theorem tape_bdd {w : Word} (hq : 0 < q) (hw : ∀ a ∈ w, a < q) : Bounded (tape w) q := by
  intro i
  by_cases h : i < w.length
  · have ha := hw w[i] (List.getElem_mem h)
    simpa [tape,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h] using ha
  · simpa [tape,List.getD_eq_getElem?_getD,
       List.getElem?_eq_none (Nat.le_of_not_gt h)] using hq

theorem clip_bdd (h : Bounded f q) {x : Nat} (hx : x ∈ clip f l r) : x < q := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact h _

def Period (f : Tape) (l r h : Nat) :=
  ∀ i, l ≤ i → i+h < r → f i = f (i+h)

def Hard (f : Tape) (p a : Nat) : Prop :=
  ∀ h, 0 < h → h < p → ¬ Period f a (a+2*p) h

theorem period_extend {u v : Nat}
    (hu : 0 < u) (hui : u < p) (hv : 0 < v) (hvi : v < p)
    (len : l+2*p ≤ r)
    (x : Period f l r u)
    (y : Period f (r+1-2*p) (r+1) v) :
    Period f l (r+1) u := by
  intro i hi last
  by_cases he : i+u < r
  · exact x i hi he
  have s := y (i-v) (by omega) (by omega)
  have t := x (i-v) (by omega) (by omega)
  have z := y (i-v+u) (by omega) (by omega)
  rw [show i-v+v=i by omega] at s
  rw [show i-v+u+v=i+u by omega] at z
  exact s.symm.trans (t.trans z)

theorem soft {i : Nat} (h : ¬ Hard f p i) :
    ∃ z, 0 < z ∧ z < p ∧ Period f i (i+2*p) z := by
  unfold Hard at h
  exact Classical.byContradiction (fun no => h (fun z hz hp per => no ⟨z,hz,hp,per⟩))

theorem overlap (hs : ∀ i, l ≤ i → i < r → ¬ Hard f p i) (hp : 2 ≤ p) :
    ∃ u, 0 < u ∧ u < p ∧ Period f l r u := by
  by_cases short : r ≤ l
  · exact ⟨1,by omega,by omega,fun i hi h => by omega⟩
  obtain ⟨u,hu,hui,per⟩ := soft (hs l (Nat.le_refl _) (by omega))
  have all : ∀ n, n ≤ r → Period f l n u := by
    intro n
    induction n with
    | zero => intro _ i _ h; omega
    | succ n ih =>
      intro hn
      by_cases small : n < l+2*p
      · exact fun i hi hj => per i hi (by omega)
      have step := hs (n+1-2*p) (by omega) (by omega)
      obtain ⟨v,hv,hvi,last⟩ := soft step
      rw [show n+1-2*p+2*p=n+1 by omega] at last
      exact period_extend hu hui hv hvi (by omega) (ih (by omega)) last
  exact ⟨u,hu,hui,all r (Nat.le_refl _)⟩

theorem least_nat (P : Nat → Prop) (h : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  obtain ⟨i,hi⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∃ j, j < i ∧ P j
    · obtain ⟨j,hj,hP⟩ := h
      exact ih j hj hP
    · exact ⟨i,hi,fun j pj => Nat.le_of_not_gt (fun hj => h ⟨j,hj,pj⟩)⟩

structure Gap (f : Tape) (p m l r : Nat) : Prop where
  sep : l+4*p ≤ r
  right : r = m ∨ r+4*p ≤ m ∧ Hard f p r
  period : ∃ h, 0 < h ∧ h < p ∧ Period f (l+4*p) (r-4*p) h

theorem Gap.last (g : Gap f p m l r) : r ≤ m := by
  have := g.right
  omega

theorem next_gap (f : Tape) (hp : 2 ≤ p) (space : l+4*p ≤ m) :
    ∃ r, Gap f p m l r := by
  let P := fun i => l+4*p ≤ i ∧ (i=m ∨ i+4*p ≤ m ∧ Hard f p i)
  obtain ⟨r,⟨sep,right⟩,least⟩ :=
    least_nat P ⟨m,space,Or.inl rfl⟩
  refine ⟨r,sep,right,overlap ?_ hp⟩
  have hr : r ≤ m := least _ ⟨space,Or.inl rfl⟩
  intro i hi hi' h
  have := least i ⟨hi,Or.inr ⟨by omega,h⟩⟩
  omega

def optionWord (f : Tape) (p a i : Nat) := clip f (a-i) (a-i+3*p)

@[simp] theorem option_len (f : Tape) (p a i : Nat) :
    (optionWord f p a i).length = 3*p := by simp [optionWord]

theorem options_neq (ha : p ≤ a) (hard : Hard f p a)
    {i j : Nat} (hi : i < j) (hj : j < p) :
    optionWord f p a i ≠ optionWord f p a j := by
  intro eq
  apply hard (j-i) (by omega) (by omega)
  intro t ht last
  let n := t-(a-j)
  have hn : n < (optionWord f p a i).length := by rw [option_len]; unfold n; omega
  have hn' : n < (optionWord f p a j).length := by rw [option_len]; unfold n; omega
  have he : (optionWord f p a i)[n] = (optionWord f p a j)[n] := by
    exact List.getElem_of_eq eq hn
  unfold optionWord at he
  rw [clip_get,clip_get,show a-i+n=t+(j-i) by unfold n; omega,
    show a-j+n=t by unfold n; omega] at he
  exact he.symm

theorem option_injective (ha : p ≤ a) (hard : Hard f p a)
    {i j : Nat} (hi : i < p) (hj : j < p)
    (eq : optionWord f p a i = optionWord f p a j) : i = j := by
  by_cases h : i < j
  · exact False.elim (options_neq ha hard h hj eq)
  by_cases h' : j < i
  · exact False.elim (options_neq ha hard h' hi eq.symm)
  omega

theorem period_blocks {n : Nat}
    (per : Period f l r h) (bound : l+n*h ≤ r) :
    clip f l (l+n*h) = copies (clip f l (l+h)) n := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [Nat.succ_mul] at bound ⊢
    rw [clip_split f (show l ≤ l+h by omega) (show l+h ≤ l+(n*h+h) by omega)]
    have shift : clip f (l+h) (l+(n*h+h)) = clip f l (l+n*h) := by
      apply List.ext_getElem
      · simp; omega
      intro i hi hj
      rw [clip_get,clip_get]
      rw [show l+h+i = l+i+h by omega]
      rw [clip_len] at hj
      exact (per (l+i) (by omega) (by omega)).symm
    rw [shift, ih (by omega)]
    simp [copies,List.replicate_succ]

/-- Place a full number of turns in the middle and keep the two margins.
The statement also covers short gaps where no turn is needed. -/
theorem split_gap (g : Gap f p m l r) (hp : 2 ≤ p) :
    ∃ (b c n : Nat) (v : Word),
      b = l+4*p ∧ b ≤ c ∧ c ≤ r ∧ r-c ≤ 5*p ∧ (r ≤ l+8*p ∨ c+4*p ≤ r) ∧
      v.length ≤ p ∧ n ≤ r-l ∧
      (∀ x ∈ v, ∃ j, f j = x) ∧ clip f b c = copies v n := by
  obtain ⟨h,hh,hh',per⟩ := g.period
  have hl := g.sep
  by_cases small : r ≤ l+8*p
  · exact ⟨l+4*p,l+4*p,0,[],rfl,Nat.le_refl _,hl,by omega,Or.inl small,Nat.zero_le _,
      Nat.zero_le _,by simp,by simp [copies]⟩
  let d := r-4*p-(l+4*p)
  let n := d/h
  have hmul : n*h+d%h=d := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod d h
  have hmod := Nat.mod_lt d hh
  have nd : n ≤ d := Nat.div_le_self d h
  have deq : d+l+8*p=r := by unfold d; omega
  refine ⟨l+4*p,l+4*p+n*h,n,clip f (l+4*p) (l+4*p+h),
    rfl,by omega,by omega,by omega,Or.inr (by omega),by simp; omega,by omega,?_,period_blocks per (by omega)⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨_, rfl⟩

#print axioms next_gap
#print axioms option_injective
#print axioms split_gap

end MatrixWords
