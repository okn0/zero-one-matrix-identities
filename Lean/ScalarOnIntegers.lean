import ClassifyWalks

/-! The cancellation catalogue leaves one equal contribution at
each of the four vertices for each labelling. -/
namespace CentralWords
open MatrixWords
variable (x : Label → Int) (Y : ZM 4) (i j a b c d : Label)

theorem cancellations :
    total (part x Y i j) (pattern a b c d) =
    total (part x Y i j)
      [(a,b,a,c,d,a),(a,c,d,a,b,a),(b,a,c,d,a,b),(c,d,a,b,a,c),(d,a,b,a,c,d)] := by
  have z1 : total (part x Y i j) [(a,a,b,c,d,a),(a,b,c,d,a,a)] = 0 := by
    simp only [total_cons,total_nil,Int.add_zero,part_eq]
    rw [show Y a b * Y b c * Y c d * Y d a * Y a a =
        Y a a * Y a b * Y b c * Y c d * Y d a by ac_rfl]
    rw [← Int.mul_add,← Int.add_mul,cancel1,Int.zero_mul,Int.mul_zero]
  have z2 : total (part x Y i j) [(a,b,a,c,b,d),(a,c,b,a,b,d)] = 0 := by
    simp only [total_cons,total_nil,Int.add_zero,part_eq]
    rw [show Y a c * Y c b * Y b a * Y a b * Y b d =
        Y a b * Y b a * Y a c * Y c b * Y b d by ac_rfl]
    rw [← Int.mul_add,← Int.add_mul,cancel2,Int.zero_mul,Int.mul_zero]
  have z3 : total (part x Y i j) [(a,b,a,c,d,b),(a,c,d,b,a,b)] = 0 := by
    simp only [total_cons,total_nil,Int.add_zero,part_eq]
    rw [show Y a c * Y c d * Y d b * Y b a * Y a b =
        Y a b * Y b a * Y a c * Y c d * Y d b by ac_rfl]
    rw [← Int.mul_add,← Int.add_mul,cancel3,Int.zero_mul,Int.mul_zero]
  have z4 : total (part x Y i j) [(a,b,c,a,d,b),(a,d,b,c,a,b)] = 0 := by
    simp only [total_cons,total_nil,Int.add_zero,part_eq]
    rw [show Y a d * Y d b * Y b c * Y c a * Y a b =
        Y a b * Y b c * Y c a * Y a d * Y d b by ac_rfl]
    rw [← Int.mul_add,← Int.add_mul,cancel4,Int.zero_mul,Int.mul_zero]
  have z5 : total (part x Y i j) [(a,b,c,a,d,c),(a,d,c,a,b,c)] = 0 := by
    simp only [total_cons,total_nil,Int.add_zero,part_eq]
    rw [show Y a d * Y d c * Y c a * Y a b * Y b c =
        Y a b * Y b c * Y c a * Y a d * Y d c by ac_rfl]
    rw [← Int.mul_add,← Int.add_mul,cancel5,Int.zero_mul,Int.mul_zero]
  have z6 : total (part x Y i j) [(a,b,c,b,d,c),(a,b,d,c,b,c)] = 0 := by
    simp only [total_cons,total_nil,Int.add_zero,part_eq]
    rw [show Y a b * Y b d * Y d c * Y c b * Y b c =
        Y a b * Y b c * Y c b * Y b d * Y d c by ac_rfl]
    rw [← Int.mul_add,← Int.add_mul,cancel6,Int.zero_mul,Int.mul_zero]
  unfold pattern
  simp only [tot_append,z1,z2,z3,z4,z6,Int.zero_add]
  split <;> simp only [z5,total_nil,Int.zero_add]

def flow (x : Label → Int) (Y : ZM 4) (a b c d : Label) :=
  common (x a) (x b) (x c) (x d) * (Y a b * Y b a * Y a c * Y c d * Y d a)

theorem contribution :
    total (part x Y i j) (pattern a b c d) =
    (pick i j a a + pick i j b b + pick i j c c + pick i j d d) * flow x Y a b c d := by
  rw [cancellations]
  simp only [total_cons,total_nil,Int.add_zero,part_eq,
    surviving2,surviving3,surviving4]
  let z := Y a b * Y b a * Y a c * Y c d * Y d a
  have e1 : Y a c * Y c d * Y d a * Y a b * Y b a = z := by unfold z; ac_rfl
  have e2 : Y b a * Y a c * Y c d * Y d a * Y a b = z := by unfold z; ac_rfl
  have e3 : Y c d * Y d a * Y a b * Y b a * Y a c = z := by unfold z; ac_rfl
  have e4 : Y d a * Y a b * Y b a * Y a c * Y c d = z := by unfold z; ac_rfl
  rw [e1,e2,e3,e4]
  rw [← Int.add_assoc,← Int.mul_add,← Int.add_mul,surviving1]
  unfold flow
  dsimp only [z]
  simp only [Int.add_mul,Int.add_assoc]

theorem scalar_diagonal (x : Label → Int) (Y : ZM 4) :
    Scalar (nine.matrix (diag x) Y) := by
  let f := fun t : Naming => flow x Y t.a t.b t.c t.d
  refine ⟨total f labellings,?_⟩
  funext i j
  rw [grouped_entry]
  have e : total (fun t => total (part x Y i j) (bundle t)) labellings =
      total (fun t => (if i=j then (1:Int) else 0) * f t) labellings := by
    apply tot_congr
    intro t ht
    unfold bundle
    rw [contribution]
    have ok := labellings_ok t ht i j
    unfold cardRule at ok
    rw [ok]
  rw [e,tot_scale]
  by_cases h : i=j <;> simp [scalar,diag,h]

theorem scalar_integer (X Y : ZM 4) : Scalar (nine.matrix X Y) :=
  diagonal_test (natural_formula nine) scalar_diagonal sep_four X Y

#print axioms scalar_integer
end CentralWords
