import BinaryCuts

/-! An explicit pool for the interiors, shared between zones. The
overhead of ordinary clock ticks depends only on used batches.
A jump after a full group of zones is charged at every batch. -/
namespace MatrixWords.Binary
variable {p q n j R Z : Nat} {clk next : Clock} {F S : Stock} {W : Word}

def slack (p R : Nat) := ((ranks p R []).scale + limit p)*p+1

def jump (p : Nat) := limit p*p+1

def tick (p : Nat) (F : Stock) (clk : Clock) : Clock
  | k@(.own ..) => clk k
  | k@(.share W j) => clk k + if j*p < F.cnt W then 1 else 0

def leap (p : Nat) (clk : Clock) : Clock := fun k => clk k+jump p

theorem tick_step (p : Nat) (F : Stock) (clk : Clock) (m : Key) :
    clk m ≤ tick p F clk m ∧ tick p F clk m ≤ clk m + 1 := by
  cases m with
  | own => simp [tick]
  | share => simp only [tick]; split <;> omega

theorem leap_step (p R : Nat) (clk : Clock) (m : Key) :
    clk m + (layout p R m).penalty < leap p clk m := by
  rw [layout_penalty,leap,jump]
  omega

def slot (Z : Nat) (clk : Clock) (W : Word) (j : Nat) : List (Point Key) :=
  (List.range W.length).flatMap fun t =>
    (List.range (clk (.share W j)+Z)).map (Point.inside (.share W j) t)

def row (Z n : Nat) (clk : Clock) (W : Word) :=
  (List.range n).flatMap (slot Z clk W)

def pool (p q R : Nat) (clk : Clock) :=
  (allPatterns p q).flatMap (row (slack p R) (2*R) clk)

def width (p : Nat) := cutoff p+4*p

def base (p q : Nat) := (allPatterns p q).length*(width p*p)

def emptyClock : Clock := fun _ => 0

@[simp] theorem slot_len (Z : Nat) (clk : Clock) (W : Word) (j : Nat) :
    (slot Z clk W j).length = W.length * (clk (.share W j) + Z) := by
  simp only [slot, List.length_flatMap,List.length_map,List.length_range,
    List.map_const',List.sum_replicate_nat]

theorem pool_contains {j t i : Nat} (hw : W ∈ allPatterns p q)
    (hj : j < 2*R) (ht : t < W.length)
    (hi : i < clk (.share W j)+slack p R) :
    Point.inside (.share W j) t i ∈ pool p q R clk := by
  apply List.mem_flatMap.mpr
  refine ⟨W,hw,List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,?_⟩⟩
  exact List.mem_flatMap.mpr ⟨t,List.mem_range.mpr ht,
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩

theorem pool_mono (p q R : Nat) (mono : ∀ m, clk m ≤ next m) :
    pool p q R clk ⊆ pool p q R next := by
  intro v hv
  obtain ⟨W,hW,hw⟩ := List.mem_flatMap.mp hv
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hw
  obtain ⟨t,ht,h'⟩ := List.mem_flatMap.mp h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h'
  apply pool_contains hW (List.mem_range.mp hj) (List.mem_range.mp ht)
  have := List.mem_range.mp hi
  have := mono (.share W j)
  omega

theorem pool_start (p q R : Nat) :
    p*(pool p q R emptyClock).length ≤ 2*R*base p q*slack p R := by
  have h (W : Word) (hw : W ∈ allPatterns p q) :
      (row (slack p R) (2*R) emptyClock W).length ≤ 2*R*(width p*slack p R) := by
    rw [row,List.length_flatMap]
    simp only [slot_len,emptyClock,Nat.zero_add,List.map_const',
      List.sum_replicate_nat,List.length_range]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (universe_small hw))
  have b := flat_size _ _ h
  unfold pool base
  exact Nat.le_trans (Nat.mul_le_mul_left p b) (Nat.le_of_eq (by ac_rfl))

theorem row_successor (Z n : Nat) (clk : Clock) (W : Word) :
    (row Z (n+1) clk W).length =
      (row Z n clk W).length + W.length*(clk (.share W n)+Z) := by
  simp [row,List.range_succ]

/-- Only the first F.cnt W / p + 1 slots of a given pattern can grow. -/
theorem row_increase (hp : 0 < p) (F : Stock) (clk : Clock) (W : Word) (n : Nat) :
    (row Z n (tick p F clk) W).length ≤
      (row Z n clk W).length + W.length * min n (F.cnt W / p + 1) := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [row_successor,row_successor]
    simp only [tick]
    by_cases active : n*p < F.cnt W
    · have le : n ≤ F.cnt W/p := by
        exact (Nat.le_div_iff_mul_le hp).mpr (Nat.le_of_lt active)
      rw [if_pos active, Nat.min_eq_left (by omega)]
      rw [Nat.min_eq_left (by omega)] at ih
      rw [show clk (.share W n)+1+Z = clk (.share W n)+Z+1 by omega,
        Nat.mul_succ, Nat.mul_succ]
      omega
    · rw [if_neg active,Nat.add_zero]
      have le : min n (F.cnt W / p+1) ≤ min (n+1) (F.cnt W / p+1) := by omega
      have hm := Nat.mul_le_mul_left W.length le
      omega

theorem row_paid (hp : 0 < p) (F : Stock) (clk : Clock)
    (hw : W ∈ allPatterns p q) (n : Nat) :
    p * (row Z n (tick p F clk) W).length ≤
      p * (row Z n clk W).length + W.length * F.cnt W + width p*p := by
  have le := Nat.mul_le_mul_left p (row_increase (Z:=Z) hp F clk W n)
  let a := min n (F.cnt W / p + 1)
  have la : a ≤ F.cnt W / p + 1 := Nat.min_le_right _ _
  have mul := Nat.mul_le_mul_left p la
  rw [Nat.mul_succ] at mul
  have two := Nat.mul_div_le (F.cnt W) p
  have add := Nat.mul_le_mul_left W.length (show p*a ≤ F.cnt W+p by omega)
  have pay : W.length*p ≤ width p*p := Nat.mul_le_mul_right p (universe_small hw)
  rw [Nat.mul_add] at add
  rw [Nat.mul_add,show p * (W.length*a)=W.length*(p*a) by ac_rfl] at le
  omega

theorem pool_paid (hp : 0 < p) (q R : Nat) (F : Stock) (clk : Clock) :
    p*(pool p q R (tick p F clk)).length ≤
      p*(pool p q R clk).length + load p q F + base p q := by
  unfold pool load base
  generalize h : allPatterns p q = L
  have sub : L ⊆ allPatterns p q := by rw [h]; exact fun _ hw => hw
  clear h
  induction L with
  | nil => simp
  | cons W l ih =>
    have z := row_paid (Z:=slack p R) hp F clk (sub List.mem_cons_self) (2*R)
    have prev := ih (fun _ hw => sub (List.mem_cons_of_mem _ hw))
    simp only [List.flatMap_cons,List.map_cons,List.length_append,
      List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul] at *
    omega

theorem mem_load (p q : Nat) (F : Stock) (hw : W ∈ allPatterns p q)
    (pos : 0 < W.length) : F.cnt W ≤ load p q F := by
  unfold load
  apply Nat.le_trans (Nat.le_mul_of_pos_left (F.cnt W) pos)
  generalize h : allPatterns p q = L at *
  clear h
  induction L with
  | nil => simp at hw
  | cons u l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hw with e | sub
    · subst u; omega
    · exact Nat.le_trans (ih sub) (Nat.le_add_left _ _)

theorem row_leap (p Z n : Nat) (clk : Clock) (W : Word) :
    (row Z n (leap p clk) W).length = (row Z n clk W).length + n*W.length*jump p := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [row_successor,row_successor,ih,leap,Nat.succ_mul,Nat.add_mul,
      show clk (.share W n)+jump p+Z = clk (.share W n)+Z+jump p by omega,
      Nat.mul_add W.length (clk _ + Z) (jump p)]
    omega

theorem pool_leap (p q R : Nat) (clk : Clock) :
    p*(pool p q R (leap p clk)).length ≤
      p*(pool p q R clk).length + 2*R*base p q*jump p := by
  unfold pool base
  generalize h : allPatterns p q = L
  have sub : L ⊆ allPatterns p q := by rw [h]; exact fun _ hw => hw
  clear h
  induction L with
  | nil => simp
  | cons W l ih =>
    have prev := ih (fun _ hw => sub (List.mem_cons_of_mem _ hw))
    have add : p*(2*R*W.length*jump p) ≤ 2*R*(width p*p)*jump p := by
      apply Nat.le_trans (m:=p*(2*R*width p*jump p))
      · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (universe_small (sub List.mem_cons_self))))
      · exact Nat.le_of_eq (by ac_rfl)
    simp only [List.flatMap_cons,List.length_append,row_leap,List.length_cons,
      Nat.succ_mul,Nat.mul_add,Nat.add_mul] at *
    omega

variable {s w : Word} {a : Strip} {g : Mark} {bs : List Strip}

theorem Located.batch (h : Located p q S F a) {m : Key} {z : Nat} {η : Word}
    (link : a.dst = .link m z η) :
    ∃ W j, m = .share W j ∧ W ∈ allPatterns p q ∧ a.body.length < W.length ∧
      j*p < F.cnt W := by
  unfold Located at h
  rw [link] at h
  cases m with
  | own => contradiction
  | share W j =>
    obtain ⟨mem,sz,t,_,hi,rfl,_⟩ := h
    exact ⟨W,_,rfl,mem,sz,Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hi⟩

theorem Day.cover (day : Day p q R clk S g F s bs w) (hp : 0 < p)
    (small : load p q F ≤ 2*R) (ha : a ∈ bs) :
    Internal (layout p R) (pool p q R clk) a := by
  intro m z η he u nz ht
  have time := (day.path.all _ ha).finish m z η he
  obtain ⟨W,j,rfl,hw,sz,active⟩ := (day.locations _ ha).batch he
  subst z
  have count := mem_load p q F hw (by omega)
  have low := Nat.le_mul_of_pos_right j hp
  apply pool_contains hw (by omega) (by omega)
  have pos : (layout p R (.share W j)).place u η < slack p R :=
    Nat.lt_succ_of_le ((ranks p R W).bound η nz)
  omega

theorem Internal.raise {L M : List (Point Key)} (ok : Internal (layout p R) L a)
    (le : L ⊆ M) : Internal (layout p R) M a :=
  fun _ _ _ he _ nz ht => le (ok _ _ _ he _ nz ht)

#print axioms pool_start
#print axioms pool_paid
#print axioms pool_leap
#print axioms Day.cover
end MatrixWords.Binary
