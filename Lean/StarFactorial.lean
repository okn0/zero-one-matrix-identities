import StarLabels

/-! The three integer recurrences and their closed forms. -/
namespace StarWords.Star
open Lean.Grind
attribute [local instance] Semiring.natCast
variable {r : Nat} {A : Type}

def rise : Nat → Nat → Int
 | 0,_ => 1
 | h+1,k => ((k:Int)+1)*(k+2)*rise h (k+2)

def slope (h k : Nat) := (3*(k:Int)+4*h+4)*rise h k
def target : Nat → Nat → Int
 | 0,_ => -1
 | h+1,k => (((h:Int)+1)*(h+2)-(k:Int)*(k+h))*rise h k

theorem slope_step (h k : Nat) :
    ((k:Int)+1)*(k+2)*(slope h (k+2)-2*rise h (k+2)) = slope (h+1) k := by
  rw [slope,slope,rise.eq_2]
  simp only [Int.natCast_add];grind

theorem target_step (h k : Nat) :
    ((k:Int)+1)*(k+2)*target h (k+2)+slope h k = target (h+1) k := by
  cases h with
  | zero => simp only [target,slope,rise];grind
  | succ h =>
    rw [target,target,slope,rise.eq_2]
    simp only [Int.natCast_add];grind

theorem base_B (k : Nat) : (Seed.origin (Even A)).B k=1 := by
  have h : (Seed.origin (Even A)).H = 1 := by
    change (1-(0:Even A))*1=1
    grind
  rw [Seed.B,h,Semiring.one_pow,Semiring.mul_one];rfl

theorem base_D (k : Nat) :
    (Seed.origin (Even A)).D k = ((3*k+4:Nat) : Even A) := by
  rw [Seed.D,base_B,Semiring.one_mul,Seed.Y,Seed.N,Seed.X,Seed.W,Seed.origin]
  dsimp only
  rw [Semiring.natCast_add,Semiring.natCast_mul]
  grind

theorem base_T (k : Nat) : (Seed.origin (Even A)).T k = -1 := by
  rw [Seed.T,base_B,Semiring.one_mul,Seed.M,Seed.W,Seed.origin]
  dsimp only;grind

theorem values {l : List (Fin r)} (h : l.Nodup) (k : Nat) :
    Even.read (labels l) ((build l).B k) = rise l.length k ∧
    Even.read (labels l) ((build l).D k) = slope l.length k ∧
    Even.read (labels l) ((build l).T k) = target l.length k := by
  induction l generalizing k with
  | nil =>
    rw [build,base_B,base_D,base_T]
    refine ⟨rfl,?_,rfl⟩
    rw [Even.read,Even.val_nat,Op.coeff,Op.int_act]
    change ((3*k+4:Nat):Int)*1=(3*(k:Int)+4*0+4)*1
    simp
  | cons i l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    obtain ⟨b,d,t⟩ := ih nd (k+2)
    have h0 := (ih nd k).2.1
    have f := fresh ne
    have o := old ne
    rw [build,List.length_cons,f.B o,f.D o,f.T o,b,d,t,h0,slope_step,target_step]
    exact ⟨rfl,rfl,rfl⟩

theorem rise_end (h k : Nat) :
    rise (h+1) k = (k+2*(h:Int)+1)*(k+2*(h:Int)+2)*rise h k := by
  induction h generalizing k with
  | zero => simp [rise]
  | succ h ih =>
    rw [rise.eq_2,ih,rise.eq_2 k h]
    simp only [Int.natCast_add];grind

def factorial : Nat → Int
 | 0 => 1
 | k+1 => ((k:Int)+1)*factorial k

theorem factorial_pos (k : Nat) : 0 < factorial k := by
  induction k with
  | zero => exact Int.zero_lt_one
  | succ k ih => rw [factorial];exact Int.mul_pos (by omega) ih

theorem rise_zero (h : Nat) : rise h 0 = factorial (2*h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [rise_end,ih,show 2*(h+1)=2*h+1+1 by omega,factorial,factorial.eq_2 (2*h)]
    simp only [Int.natCast_add,Int.natCast_mul];grind

def value (n : Nat) := (n:Int)*(n-1)*factorial (2*n-4)
theorem value_pos {n : Nat} (hn : 2 ≤ n) : 0 < value n :=
  Int.mul_pos (Int.mul_pos (by omega) (by omega)) (factorial_pos _)

theorem all_values (hr : 1 ≤ r) :
    let g := build (List.finRange r)
    Even.read (Slots.order (2*r)) (g.M*g.j) = value (r+1) := by
  dsimp only
  have t := (values (MatrixWords.indices r) 0).2.2
  rw [all_labels,List.length_finRange,Seed.T,Seed.B,Semiring.pow_zero,Semiring.mul_one,
    CommSemiring.mul_comm (α:=Even (Lab r))] at t
  rw [t]
  cases r with
  | zero => omega
  | succ h =>
    rw [target,rise_zero,value,show 2*(h+1+1)-4=2*h by omega]
    simp only [Int.natCast_succ];grind

#print axioms all_values
#print axioms value_pos
end StarWords.Star
