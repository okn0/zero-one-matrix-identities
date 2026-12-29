import StarTrace

/-! The explicit star substitution. Both scalarity and the value
are verified on the same polynomial expression. -/
namespace StarWords
open Lean.Grind Slots
variable {r : Nat}

namespace Star
def input (r : Nat) : Inputs (r+1) (2*r) :=
  fun a => fan (fun i => if a=left i then 1 else 0) (fun i => if a=right i then 1 else 0)

theorem linear_input (b : Bool) :
    axis b (input r)=fan (fun i => letter b (left i)) (fun i => letter b (right i)) := by
  apply Sq.ext
  intro i j
  change sum (fun a => letter b a * Op.int (input r a i j)) (List.finRange (2*r)) = _
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      rw [fan.zz]
      apply sum_zero;intro a _
      simp [input,Semiring.mul_zero]
    | succ j =>
      rw [fan.upper,fin_single (left j)]
      · simp [input,Semiring.mul_one]
      · intro i e; simp [input,e,Semiring.mul_zero]
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      rw [fan.lower,fin_single (right i)]
      · simp [input,Semiring.mul_one]
      · intro j e; simp [input,e,Semiring.mul_zero]
    | succ j =>
      rw [fan.leaves]
      apply sum_zero;intro a _
      simp [input,Semiring.mul_zero]

theorem dots (l : List (Fin r)) :
    sum (fun i => (branch i).u*(branch i).v) l = (build l).a.val ∧
    sum (fun i => (branch i).u*(branch i).t) l = (build l).b.val ∧
    sum (fun i => (branch i).s*(branch i).v) l = (build l).c.val ∧
    sum (fun i => (branch i).s*(branch i).t) l = (build l).d.val := by
  induction l with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons i l ih =>
    obtain ⟨ha,hb,hc,hd⟩ := ih
    simp only [sum_cons,ha,hb,hc,hd,build]
    exact ⟨Semiring.add_comm ..,Semiring.add_comm ..,Semiring.add_comm ..,Semiring.add_comm ..⟩

theorem data (r : Nat) : Branch.Data branch (build (List.finRange r)) := by
  obtain ⟨a,b,c,d⟩ := dots (List.finRange r)
  exact ⟨a,b,c,d⟩

theorem extracted (hr : 1 ≤ r) :
    Op.coeff (order (2*r)) (Branch.G (r:=r) branch).tr = value (r+1) := by
  rw [(data r).trace,Op.coeff_add]
  have nil : Op.coeff (order (2*r)) (Op.int ((r:Int)+2))=0 := by
    have n : order (2*r) ≠ [] := fun h => by
      have e := len_order (2*r);rw [h,List.length_nil] at e;omega
    unfold Op.coeff
    rw [Op.int_act]
    cases e : order (2*r) with
    | nil => contradiction
    | cons => exact Int.mul_zero _
  rw [nil,Int.zero_add]
  exact all_values hr

theorem height_eq (hr : 1 ≤ r) : height (input r) = value (r+1) := by
  have h := extracted hr
  rw [Branch.G,resolvent,Sq.tr_add,Op.coeff_add,
    ((Branch.xg branch).opart (Branch.yg branch)).tr.zero_odd (by rw [len_order];omega),
    Int.add_zero] at h
  rw [height,linear_input,linear_input];exact h

theorem output (hr : 1 ≤ r) : formula (input r) = Sq.scalar (value (r+1)) := by
  exact (central_integer (n:=r+1) (by omega) (input r)).trans (congrArg Sq.scalar (height_eq hr))

theorem positive (hr : 1 ≤ r) : 0 < formula (input r) 0 0 := by
  rw [output hr,Sq.at_scalar,if_pos rfl]
  exact value_pos (by omega)

end Star

theorem integer_example {n : Nat} (hn : 2 ≤ n) :
    ∃ H : Inputs n (2*(n-1)), formula H = Sq.scalar (Star.value n) ∧ 0 < Star.value n := by
  cases n with
  | zero => omega
  | succ r => exact ⟨Star.input r,Star.output (by omega),Star.value_pos hn⟩

#print axioms Star.output
#print axioms integer_example
end StarWords
