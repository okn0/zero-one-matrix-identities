import ChronologicalZones

/-!
One slot per name, level and active zone. We preallocate p extra indices
for each name and level, to hold the suffix ranks. A clock step is charged
only for batches present in the current zone.
-/
namespace MatrixWords
variable {p q n j M : Nat} {clk : Clock} {F : Stock} {W : Word}

def slot (p : Nat) (clk : Clock) (W : Word) (j : Nat) : List (Site Key) :=
  (List.range W.length).flatMap fun t =>
    (List.range (clk (.share W j)+p)).map (Site.main (.share W j) t)

def row (p n : Nat) (clk : Clock) (W : Word) :=
  (List.range n).flatMap (slot p clk W)

def pool (p q M : Nat) (clk : Clock) :=
  (allPatterns p q).flatMap (row p (2*M) clk)

def width (p : Nat) := p*p+4*p

def fee (p q : Nat) := (allPatterns p q).length*(width p*p)

def emptyClock : Clock := fun _ => 0

@[simp] theorem slot_len (p : Nat) (clk : Clock) (W : Word) (j : Nat) :
    (slot p clk W j).length = W.length * (clk (.share W j) + p) := by
  simp only [slot, List.length_flatMap,List.length_map,List.length_range,
    List.map_const',List.sum_replicate_nat]

theorem pool_contains {j t i : Nat} (hw : W ∈ allPatterns p q)
    (hj : j < 2*M) (ht : t < W.length)
    (hi : i < clk (.share W j)+p) :
    Site.main (.share W j) t i ∈ pool p q M clk := by
  apply List.mem_flatMap.mpr
  refine ⟨W,hw,List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,?_⟩⟩
  exact List.mem_flatMap.mpr ⟨t,List.mem_range.mpr ht,
    List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩

theorem pool_grows (p q M : Nat) (F : Stock) (clk : Clock) :
    pool p q M clk ⊆ pool p q M (tick p F clk) := by
  intro v hv
  obtain ⟨W,hW,hw⟩ := List.mem_flatMap.mp hv
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hw
  obtain ⟨t,ht,h'⟩ := List.mem_flatMap.mp h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h'
  apply pool_contains hW (List.mem_range.mp hj) (List.mem_range.mp ht)
  have := List.mem_range.mp hi
  simp only [tick]
  omega

theorem pool_start (p q M : Nat) :
    (pool p q M emptyClock).length ≤ 2*M*fee p q := by
  have h (W : Word) (hw : W ∈ allPatterns p q) :
      (row p (2*M) emptyClock W).length ≤ 2*M*(width p*p) := by
    rw [row,List.length_flatMap]
    simp only [slot_len,emptyClock,Nat.zero_add,List.map_const',
      List.sum_replicate_nat,List.length_range]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right p (universe_small hw))
  have b := flat_size _ _ h
  unfold pool fee
  exact Nat.le_trans b (Nat.le_of_eq (by ac_rfl))

theorem row_successor (p n : Nat) (clk : Clock) (W : Word) :
    (row p (n+1) clk W).length =
      (row p n clk W).length + W.length*(clk (.share W n)+p) := by
  simp [row,List.range_succ]

/-- Only the first F.cnt W / p + 1 slots of a given pattern can grow. -/
theorem row_increase (hp : 0 < p) (F : Stock) (clk : Clock) (W : Word) (n : Nat) :
    (row p n (tick p F clk) W).length ≤
      (row p n clk W).length + W.length * min n (F.cnt W / p + 1) := by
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
      rw [show clk (.share W n)+1+p = clk (.share W n)+p+1 by omega,
        Nat.mul_succ, Nat.mul_succ]
      omega
    · rw [if_neg active,Nat.add_zero]
      have le : min n (F.cnt W / p+1) ≤ min (n+1) (F.cnt W / p+1) := by omega
      have hm := Nat.mul_le_mul_left W.length le
      omega

theorem row_paid (hp : 0 < p) (F : Stock) (clk : Clock)
    (hw : W ∈ allPatterns p q) (n : Nat) :
    p * (row p n (tick p F clk) W).length ≤
      p * (row p n clk W).length + W.length * F.cnt W + width p*p := by
  have le := Nat.mul_le_mul_left p (row_increase hp F clk W n)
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

theorem pool_paid (hp : 0 < p) (q M : Nat) (F : Stock) (clk : Clock) :
    p*(pool p q M (tick p F clk)).length ≤
      p*(pool p q M clk).length + mass p q F + fee p q := by
  unfold pool mass fee
  generalize h : allPatterns p q = L
  have sub : L ⊆ allPatterns p q := by rw [h]; exact fun _ hw => hw
  clear h
  induction L with
  | nil => simp
  | cons W l ih =>
    have z := row_paid hp F clk (sub List.mem_cons_self) (2*M)
    have prev := ih (fun _ hw => sub (List.mem_cons_of_mem _ hw))
    simp only [List.flatMap_cons,List.map_cons,List.length_append,
      List.sum_cons,List.length_cons,Nat.mul_add,Nat.succ_mul] at *
    omega

theorem mem_mass (p q : Nat) (F : Stock) (hw : W ∈ allPatterns p q)
    (pos : 0 < W.length) : F.cnt W ≤ mass p q F := by
  unfold mass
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

theorem active_in_pool {t i : Nat}
    (hp : 0 < p) (hm : mass p q F ≤ 2*M)
    (valid : Address p q (fresh n) F (.share W j))
    (ht : t < W.length) (hi : i ≤ p) :
    Site.main (.share W j) t (clk (.share W j)+i) ∈ pool p q M (tick p F clk) := by
  obtain ⟨hw,pos,active⟩ := valid
  have lh := mem_mass p q F hw pos
  have low := Nat.le_mul_of_pos_right j hp
  apply pool_contains hw (by omega) ht
  simp only [tick,if_pos active]
  omega

#print axioms pool_paid
#print axioms active_in_pool
end MatrixWords
