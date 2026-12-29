import PrivatePaths

/-!
A causal sum of powers of a block. The coefficient sequence changes
by a one-place shift after reading a block. A periodic sequence
therefore needs as many phases as its period.
-/
namespace MatrixWords.Binary

variable {u v w B : Word} {x y : Nat → Int} {f g : Series}
  {m r d p j cap : Nat}

@[simp] theorem copies_size (B : Word) (r : Nat) :
    (copies B r).length = r*B.length := by
  simp [copies,List.length_flatten,List.map_replicate,List.sum_replicate_nat]

@[simp] theorem copies_next (B : Word) (r : Nat) :
    copies B (r+1) = B ++ copies B r := by simp [copies,List.replicate_succ]

def loopSum (B : Word) (x : Nat → Int) (g : Series) (m : Nat) (w : Word) :=
  total (fun r => x r * delay (copies B r) g w) (List.range (m+1))

def loopF (B : Word) (x : Nat → Int) (g : Series) : Series :=
  fun w => loopSum B x g w.length w

theorem loop_bound (pos : 0 < B.length) (x : Nat → Int) (g : Series)
    (le : w.length ≤ m) : loopSum B x g m w = loopF B x g w := by
  induction m with
  | zero => rw [loopF,show w.length=0 by omega]
  | succ m ih =>
    by_cases small : w.length ≤ m
    · have large : w.length < (copies B (m+1)).length := by
        rw [copies_size]
        have := Nat.le_mul_of_pos_right (m+1) pos
        omega
      unfold loopSum
      rw [List.range_succ,tot_append,total_cons,total_nil,too_long large]
      simp only [Int.mul_zero,Int.add_zero]
      exact ih small
    · rw [loopF,show w.length=m+1 by omega]

theorem loop_formula (pos : 0 < B.length) (x : Nat → Int) (g : Series) :
    loopF B x g = plus (fun w => x 0 * g w)
       (delay B (loopF B (fun r => x (r+1)) g)) := by
  funext w
  have h := loop_bound pos x g (show w.length ≤ w.length+1 by omega)
  let tail := fun r => x (r+1)
  have eq : delay B (loopSum B tail g w.length) w = delay B (loopF B tail g) w := by
    rw [delay_test,delay_test]
    split
    · exact loop_bound pos _ _ (by simp)
    · rfl
  have head : copies B 0 = [] := rfl
  rw [← h,plus,← eq]
  unfold loopSum
  rw [List.range_succ_eq_map,total_cons,tot_map,head,delay_nil,
    delay_sum B _ tail (fun r => delay (copies B r) g)]
  simp only [copies_next,delay_append,tail]

theorem loop_plus (B : Word) (x y : Nat → Int) (g : Series) :
    loopF B (plus x y) g = plus (loopF B x g) (loopF B y g) := by
  funext w
  simp only [loopF,loopSum,plus,Int.add_mul,tot_add]

theorem loop_empty (B : Word) (g : Series) :
    loopF B (originVec Nat) g = silent := by
  funext w
  exact tot_zero (l:=List.range (w.length+1)) (fun _ _ => Int.zero_mul _)

def orbit (B : Word) (d b j : Nat) (g : Series) :=
  loopF B (fun r => pulse d b (j+r)) g

@[simp] theorem orbit_start (B : Word) (d b : Nat) (g : Series) :
    orbit B d b 0 g = loopF B (pulse d b) g := by simp [orbit]

theorem orbit_step (pos : 0 < B.length) (d b j : Nat) (g : Series) :
    orbit B d b j g = plus (if j%d=b%d then g else silent)
      (delay B (orbit B d b ((j+1)%d) g)) := by
  have eq : (fun r => pulse d b (j+(r+1))) =
      fun r => pulse d b ((j+1)%d+r) := by
    funext r
    simp only [pulse,Nat.mod_add_mod]
    rw [show j+(r+1)=j+1+r by omega]
  unfold orbit
  rw [loop_formula pos,eq]
  by_cases h : j%d=b%d
  · simp [pulse,h]
  · simp [pulse,h,silent]
    rfl

def passage (u B v : Word) (r : Nat) := u ++ copies B r ++ v
def transfer (u B v : Word) (x : Nat → Int) (g : Series) :=
  delay u (loopF B x (delay v g))

theorem transfer_sum (pos : 0 < B.length) (u v : Word) (x : Nat → Int) (g : Series)
    (le : w.length ≤ m) :
    transfer u B v x g w =
      total (fun r => x r * delay (passage u B v r) g w) (List.range (m+1)) := by
  have eq : transfer u B v x g w = delay u (loopSum B x (delay v g) m) w := by
    rw [transfer,delay_test,delay_test]
    split
    · exact (loop_bound pos _ _ (by rw [List.length_drop]; omega)).symm
    · rfl
  rw [eq]
  unfold loopSum
  rw [delay_sum u _ x (fun r => delay (copies B r) (delay v g))]
  simp only [passage,delay_append]

#print axioms orbit_step
#print axioms transfer_sum
end MatrixWords.Binary
