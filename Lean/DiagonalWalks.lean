import NineTerms

/-! The diagonal entry calculation with one argument diagonal.
The path has two endpoints and four internal vertices. -/
namespace CentralWords
open MatrixWords

abbrev Label := Fin 4
abbrev Path := Label × Label × Label × Label × Label × Label

def paths (i j : Label) : List Path :=
  (List.finRange 4).flatMap fun a =>
  (List.finRange 4).flatMap fun b =>
  (List.finRange 4).flatMap fun c =>
  (List.finRange 4).map fun d => (i,a,b,c,d,j)

def marks (x : Label → Int) : Path → Slot → Int
  | (u,a,b,c,d,v) => point (x u) (x a) (x b) (x c) (x d) (x v)

def edges (Y : ZM 4) : Path → Int
  | (u,a,b,c,d,v) => Y u a * Y a b * Y b c * Y c d * Y d v

def weight (x : Label → Int) (Y : ZM 4) (w : Path) :=
  nine.atPoint (marks x w) * edges Y w

theorem xrun {n : Nat} (x : Fin n → Int) (Y : ZM n) (r : Nat) (w : Word)
    (i j : Fin n) :
    matrixWord (pair (diag x) Y) (List.replicate r 0 ++ w) i j =
    x i ^ r * matrixWord (pair (diag x) Y) w i j := by
  induction r with
  | zero => simp [Int.pow_zero]
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,matrixWord]
    change (diag x ⬝ _) i j = _
    rw [diag_times, ih, Int.pow_succ]
    ac_rfl

theorem xlast {n : Nat} (x : Fin n → Int) (Y : ZM n) (r : Nat) :
    matrixWord (pair (diag x) Y) (List.replicate r 0) = diag (fun i => x i ^ r) := by
  funext i j
  have h := xrun x Y r [] i j
  rw [List.append_nil,matrixWord] at h
  rw [h]
  by_cases e : i=j <;> simp [diag,e]

theorem step (x : Label → Int) (Y : ZM 4) (r : Nat) (w : Word) (i j : Label) :
    matrixWord (pair (diag x) Y) (List.replicate r 0 ++ 1::w) i j =
      total (fun a => x i ^ r * (Y i a * matrixWord (pair (diag x) Y) w a j))
        (List.finRange 4) := by
  rw [xrun,matrixWord,tot_scale]
  rfl

theorem last_step (x : Label → Int) (Y : ZM 4) (r s : Nat) (i j : Label) :
    matrixWord (pair (diag x) Y)
      (List.replicate r 0 ++ 1::List.replicate s 0) i j =
    x i ^ r * (Y i j * x j ^ s) := by
  rw [xrun,matrixWord,xlast,times_diag]
  rfl

theorem diagonal_word (x : Label → Int) (Y : ZM 4) (l : List Slot) (i j : Label) :
    matrixWord (pair (diag x) Y) (toWord l) i j =
    total (fun w => Slots.powers (marks x w) l * edges Y w) (paths i j) := by
  unfold toWord word5 paths
  simp only [tot_join,tot_map]
  rw [step]
  apply tot_congr
  intro a _
  rw [step,← tot_scale,← tot_scale]
  apply tot_congr
  intro b _
  rw [step,← tot_scale,← tot_scale,← tot_scale,← tot_scale]
  apply tot_congr
  intro c _
  rw [step]
  simp only [← tot_scale]
  apply tot_congr
  intro d _
  rw [last_step]
  simp only [Slots.powers,marks,point,edges]
  ac_rfl

theorem diagonal_nine (x : Label → Int) (Y : ZM 4) (i j : Label) :
    nine.matrix (diag x) Y i j = total (weight x Y) (paths i j) := by
  unfold Slots.matrix evalTerms
  simp only [Int.cast_id,diagonal_word,← tot_scale]
  rw [tot_swap]
  apply tot_congr
  intro w _
  unfold weight
  rw [← Slots.point_sum, ← right_factor]
  apply tot_congr
  intro t _
  rw [Int.mul_assoc]

#print axioms diagonal_nine
end CentralWords
