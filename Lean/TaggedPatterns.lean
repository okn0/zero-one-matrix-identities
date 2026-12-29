import VertexCharges

/-!
Patterns for the longer threshold. The names and the counter store
come from the single-rank construction, but the second table also
records the first 3p letters of the next piece.
-/
namespace MatrixWords.Binary

variable {f : Tape} {p q R l r a m i j : Nat} {w : Word}

def rawPatterns (p q : Nat) : List Word :=
  (words q (12*p)).flatMap fun a =>
    (words q p).flatMap fun u =>
      (List.range (cutoff p+1)).flatMap fun n =>
        (words q (12*p)).map fun b => a ++ copies u n ++ b

def allPatterns (p q : Nat) : List Word :=
  unique ((rawPatterns p q).filter (fun w => decide (w.length ≤ cutoff p+4*p)))

theorem universe_nodup (p q : Nat) : (allPatterns p q).Nodup := unique_nodup _

theorem universe_small (hw : w ∈ allPatterns p q) : w.length ≤ cutoff p+4*p := by
  exact of_decide_eq_true (List.mem_filter.mp (unique_mem.mp hw)).2

theorem universe_size (p q : Nat) :
    (allPatterns p q).length ≤ (q+1)^(25*p)*(cutoff p+1) := by
  unfold allPatterns
  apply Nat.le_trans (unique_size _)
  apply Nat.le_trans (List.length_filter_le _ _)
  have sizes : (q+1)^(25*p)*(cutoff p+1) =
      (q+1)^(12*p) * ((q+1)^p * ((cutoff p+1)*(q+1)^(12*p))) := by
    rw [show 25*p=12*p+(p+12*p) by omega,Nat.pow_add,Nat.pow_add]
    ac_rfl
  rw [sizes]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (words_bound q (12*p)))
  apply flat_size
  intro a _
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (words_bound q p))
  apply flat_size
  intro u _
  apply Nat.le_trans _ (Nat.mul_le_mul_right ((q+1)^(12*p)) (Nat.le_of_eq (List.length_range (n:=cutoff p+1))))
  apply flat_size
  intro n _
  rw [List.length_map]
  exact words_bound q _

theorem pattern_mem (g : Gap f p m l r) (hp : 2 ≤ p) (h : Bounded f q)
    (hl : p ≤ l) (size : r-l ≤ cutoff p) : pattern f p l r ∈ allPatterns p q := by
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


def extended (p : Nat) (w : Word) : Table :=
  (List.range p).map (fun i => w.take (w.length-i))

def ranks (p R : Nat) (w : Word) : Ranking where
  p := p
  J := limit p
  R := R
  f := 3*p
  bare := variants p w
  tagged := extended p w
  bsize := by simp
  tsize := by simp [extended]

def layout (p R : Nat) : Layout Key
  | .share w _ => ranks p R w
  | .own _ _ => ranks p R []

@[simp] theorem layout_R (p R : Nat) (k : Key) : (layout p R k).R = R := by
  cases k <;> rfl

@[simp] theorem layout_f (p R : Nat) (k : Key) : (layout p R k).f = 3*p := by
  cases k <;> rfl

@[simp] theorem layout_penalty (p R : Nat) (k : Key) :
    (layout p R k).penalty = limit p * p := by cases k <;> rfl

theorem extended_mem (f : Tape) (hl : p ≤ l) (hr : l ≤ r) (hi : i < p) :
    clip f (l-p) (r-i+3*p) ∈ extended p (pattern f p l r) := by
  apply List.mem_map.mpr
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  rw [pattern_len f hl hr,show r-l+4*p-i = r-i+3*p-(l-p) by omega]
  exact clip_take f (by omega) (by omega)

theorem valid_cut {c : Nat}
    (f : Tape) (R : Nat) (hl : p ≤ l) (sep : l+4*p ≤ r)
    (short : r-l ≤ cutoff p) (hi : i < p)
    (left : l-p ≤ c) (right : c ≤ r-i) :
    (ranks p R (pattern f p l r)).Valid (clip f c (r-i)) (optionWord f p r i) := by
  refine ⟨pattern_covers hl (by omega) hi left right,?_,?_,option_len _ _ _ _⟩
  · rw [optionWord,← clip_split f right (Nat.le_add_right _ _)]
    exact clip_occurs left (by omega) (extended_mem f hl (by omega) hi)
  · change (clip f c (r-i)).length ≤ cutoff p+p
    rw [clip_len]
    omega

def load (p q : Nat) (S : Stock) :=
  ((allPatterns p q).map fun w => w.length*S.cnt w).sum

@[simp] theorem fresh_load (p q i : Nat) : load p q (fresh i) = 0 := by
  simp [load,fresh,List.sum_replicate_nat,List.map_const']

theorem load_next (p q : Nat) (S : Stock) (w : Word) (j : Nat) :
    load p q (consume S (.share w j)) ≤ load p q S + w.length := by
  let g := fun a : Word => a.length * (consume S (.share w j)).cnt a
  let f := fun a : Word => a.length * S.cnt a
  have h : ∀ a, a ≠ w → g a = f a := by
    intro a ne
    simp [g,f,consume,ne]
  have hh : g w = f w + w.length := by simp [g,f,consume,Nat.mul_succ]
  have eq := sum_support (universe_nodup p q) h hh
  unfold load
  rw [eq]
  unfold f
  split <;> omega

#print axioms universe_size
#print axioms valid_cut
#print axioms load_next
end MatrixWords.Binary
