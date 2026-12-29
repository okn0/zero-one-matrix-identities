import JoiningRecords
import WindowPatterns

/-!
Allocation within a zone. Private tickets are never reused. Public
occurrences are counted per pattern, and divided into batches of p.
The zone clock will be updated only for names used in this zone.
-/
namespace MatrixWords

inductive Key where
  | own (ticket : Nat) (sample : Word)
  | share (pat : Word) (batch : Nat)
deriving DecidableEq, Repr

abbrev Clock := Key → Nat
abbrev Piece := Block Key
abbrev Cut := Port Key

def clockAt (clk : Clock) : Key → Nat
  | .own _ _ => 0
  | k@(.share _ _) => clk k

def atCut (clk : Clock) (u : Key) : Cut := (u,clockAt clk u)
def samples (p : Nat) : Catalog Key
  | .own _ w => [w]
  | .share W _ => variants p W

structure Stock where
  uid : Nat
  cnt : Word → Nat

def fresh (n : Nat) : Stock := ⟨n,fun _ => 0⟩

def consume (S : Stock) : Key → Stock
  | .own _ _ => {S with uid := S.uid+1}
  | .share W _ => {S with cnt := fun u => if u = W then S.cnt u+1 else S.cnt u}

structure Later (S R : Stock) : Prop where
  uid : S.uid ≤ R.uid
  cnt : ∀ w, S.cnt w ≤ R.cnt w

def weight : Key → Nat
  | .own _ _ => 0
  | .share W _ => W.length

def mass (p q : Nat) (S : Stock) :=
  ((allPatterns p q).map fun w => w.length * S.cnt w).sum

def charge (a : Piece) : Nat := a.ring.length +
    match a.dst.1 with
    | .own _ _ => a.normal.length
    | .share _ _ => 0

def cost (bs : List Piece) := (bs.map charge).sum

variable {p q m l r k j : Nat} {S R F : Stock} {clk : Clock} {u v : Key}
  {a b : Piece} {bs : List Piece}

theorem Later.refl (S : Stock) : Later S S :=
  ⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩

theorem Later.trans (h : Later S R) (k : Later R F) : Later S F :=
  ⟨Nat.le_trans h.uid k.uid,fun w => Nat.le_trans (h.cnt w) (k.cnt w)⟩

theorem after_consume (S : Stock) (u : Key) : Later S (consume S u) := by
  cases u with
  | own => exact ⟨Nat.le_succ _,fun _ => Nat.le_refl _⟩
  | share W j =>
    refine ⟨Nat.le_refl _,?_⟩
    intro w
    simp only [consume]
    split <;> omega

@[simp] theorem cost_cons (a : Piece) (bs : List Piece) :
    cost (a::bs) = charge a + cost bs := by simp [cost]

@[simp] theorem mass_zero (p q i : Nat) : mass p q (fresh i) = 0 := by
  simp [mass,fresh,List.sum_replicate_nat,List.map_const']

theorem sum_support {L : List Word} {W : Word} {g f : Word → Nat}
    (nodup : L.Nodup) (outside : ∀ w, w ≠ W → g w = f w)
    (atW : g W = f W + k) :
    (L.map g).sum = (L.map f).sum + if W ∈ L then k else 0 := by
  induction L with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp nodup
    simp only [List.map_cons,List.sum_cons,ih nd,List.mem_cons]
    by_cases h : a = W
    · subst a
      simp only [atW, if_neg ha, true_or, if_true, eq_self]
      omega
    · rw [outside _ h]
      simp only [Ne.symm h, false_or]
      omega

theorem mass_step (p q : Nat) (S : Stock) (u : Key) :
    mass p q (consume S u) ≤ mass p q S + weight u := by
  cases u with
  | own => exact Nat.le_refl _
  | share W j =>
    let g := fun w : Word => w.length * (consume S (.share W j)).cnt w
    let f := fun w : Word => w.length * S.cnt w
    have h : ∀ w, w ≠ W → g w = f w := by
      intro w ne
      simp [g,f,consume,ne]
    have hh : g W = f W + W.length := by simp [g,f,consume,Nat.mul_succ]
    have eq := sum_support (universe_nodup p q) h hh
    unfold mass
    rw [eq]
    simp only [weight,f]
    split <;> omega

/-- The terminal ticket is still free. All preceding private origins have
smaller tickets. For public origins remember the exact occurrence number. -/
def Origin (p q : Nat) (S F : Stock) (a : Piece) : Prop :=
  match a.src.1 with
  | .own i _ => S.uid ≤ i ∧ i < F.uid
  | .share W j =>
      W ∈ allPatterns p q ∧ 0 < W.length ∧ a.reps = 0 ∧
      ∃ t, S.cnt W ≤ t ∧ t < F.cnt W ∧ j = t/p ∧
        3*p ≤ a.normal.length ∧
        a.normal.take (3*p) = variant p W (offset p W t)

def Address (p q : Nat) (S F : Stock) (u : Key) : Prop :=
  match u with
  | .own i _ => S.uid ≤ i ∧ i ≤ F.uid
  | .share W j => W ∈ allPatterns p q ∧ 0 < W.length ∧ j*p < F.cnt W

structure Bounds (p q : Nat) (clk : Clock) (S F : Stock) (bs : List Piece) : Prop where
  later : Later S F
  table : InTable (samples p) bs
  starts : ∀ b ∈ bs, b.src = atCut clk b.src.1 ∧ Origin p q S F b
  ends : ∀ b ∈ bs, b.dst = atCut clk b.dst.1 ∧ Address p q S F b.dst.1

def Head (p q : Nat) (S : Stock) (a : Piece) : Prop :=
  match a.src.1 with
  | .own i _ => S.uid = i
  | .share W j =>
    W ∈ allPatterns p q ∧ 0 < W.length ∧ j = S.cnt W / p ∧ a.reps = 0 ∧
    3*p ≤ a.normal.length ∧
    a.normal.take (3*p) = variant p W (offset p W (S.cnt W)) ∧
    ∀ t, S.cnt W < t → S.cnt W / p = t/p →
      variant p W (offset p W t) < variant p W (offset p W (S.cnt W))

theorem Origin.lower (le : Later S R) (h : Origin p q R F a) :
    Origin p q S F a := by
  unfold Origin at *
  cases e : a.src.1 <;> simp only [e] at h
  · exact ⟨Nat.le_trans le.uid h.1, h.2⟩
  · obtain ⟨h1,h2,h3,t,lb,ht⟩ := h
    exact ⟨h1,h2,h3,t,Nat.le_trans (le.cnt _) lb,ht⟩

theorem Address.lower (le : Later S R) (h : Address p q R F u) :
    Address p q S F u := by
  cases u with
  | own => exact ⟨Nat.le_trans le.uid h.1,h.2⟩
  | share => exact h

theorem Head.origin (h : Head p q S a) (hF : Later (consume S a.src.1) F) :
    Origin p q S F a := by
  unfold Head at h
  unfold Origin
  cases e : a.src.1 with
  | own i s =>
    rw [e] at h hF
    have hl : S.uid+1 ≤ F.uid := hF.uid
    change S.uid = i at h
    exact ⟨Nat.le_of_eq h, by omega⟩
  | share W j =>
    rw [e] at h hF
    have hi := hF.cnt W
    simp only [consume,if_true] at hi
    obtain ⟨h1,h2,h3,h4,h5,h6,_⟩ := h
    exact ⟨h1,h2,h4,S.cnt W,Nat.le_refl _,hi,h3,h5,h6⟩

theorem Head.compare (ha : Head p q S a) (hb : Origin p q (consume S a.src.1) F b)
    (hs : b.src = a.src) : b.reps = 0 ∧ Ahead b.normal a.normal := by
  unfold Head at ha
  unfold Origin at hb
  rw [hs] at hb
  cases e : a.src.1 with
  | own i s =>
    simp only [e,consume] at ha hb
    omega
  | share W j =>
    simp only [e,consume,if_true] at ha hb
    obtain ⟨_,_,hj,_,len,he,order⟩ := ha
    obtain ⟨_,_,hr,t,lo,_,hj',len',he'⟩ := hb
    exact ⟨hr,ahead_take len' len (by rw [he,he']; exact order t lo (hj.symm.trans hj'))⟩

theorem Head.lock (ha : Head p q S a) (hr : a.reps ≠ 0)
    (hb : Address p q (consume S a.src.1) F v) : v ≠ a.src.1 := by
  intro h
  subst v
  unfold Head at ha
  unfold Address at hb
  cases e : a.src.1 <;> simp only [e,consume] at ha hb
  · omega
  · exact hr ha.2.2.2.1

theorem Head.unique (ha : Head p q S a) (hr : a.reps ≠ 0)
    (hb : Origin p q (consume S a.src.1) F b) : b.src ≠ a.src := by
  intro hs
  unfold Head at ha
  unfold Origin at hb
  rw [hs] at hb
  cases e : a.src.1 <;> simp only [e,consume] at ha hb
  · omega
  · exact hr ha.2.2.2.1

/-- Attach a block at the left end of a zone, supplying the exact hypotheses
of the abstract joining theorem. -/
theorem push {z : Cut} (ha : Head p q S a)
    (hs : a.src = atCut clk a.src.1) (hd : a.dst = atCut clk a.dst.1)
    (table : occurs (samples p a.dst.1) a.body)
    (addr : Address p q (consume S a.src.1) F a.dst.1)
    (bound : Bounds p q clk (consume S a.src.1) F bs)
    (plan : Plan a.dst bs z) :
    Bounds p q clk S F (a::bs) ∧ Plan a.src (a::bs) z := by
  have step := after_consume S a.src.1
  have ext : Bounds p q clk S F (a::bs) := by
    refine ⟨step.trans bound.later, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact table
      · exact bound.table b hb
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨hs,ha.origin bound.later⟩
      · exact ⟨(bound.starts b hb).1,(bound.starts b hb).2.lower step⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨hd,addr.lower step⟩
      · exact ⟨(bound.ends b hb).1,(bound.ends b hb).2.lower step⟩
  refine ⟨ext, Plan.cons ?_ plan⟩
  constructor
  · intro b hb eq
    exact ha.compare (bound.starts b hb).2 eq
  · intro b hb _ c hc he
    have h1 := (ext.ends b hb).1
    have h2 := (ext.ends c hc).1
    exact Nat.le_of_eq (congrArg Prod.snd
      (h1.trans ((congrArg (atCut clk) he.symm).trans h2.symm)))
  · exact fun hr h => ha.lock hr addr (congrArg Prod.fst h)
  · intro hr b hb
    exact ⟨ha.unique hr (bound.starts b hb).2,
      fun h => ha.lock hr (bound.ends b hb).2 (congrArg Prod.fst h)⟩

theorem bounds_nil (p q : Nat) (clk : Clock) (S : Stock) :
    Bounds p q clk S S [] := by
  exact ⟨.refl _, by simp [InTable],by simp,by simp⟩

#print axioms push
#print axioms mass_step

end MatrixWords
