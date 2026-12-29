import AuxiliarySlots

/-! Scalarity of the explicit degree 4n-4 construction on arbitrary
integer matrix inputs. Both exterior lists use the same tuple. -/
namespace StarWords
open Lean.Grind Slots
variable {n m : Nat}

abbrev Inputs (n m : Nat) := Fin m → Sq n Int

def linear (u : Fin m → CO m) (H : Inputs n m) : Box n (Slots m) :=
  ⟨fun i j => sum (fun a => u a * Op.int (H a i j)) (List.finRange m)⟩
def axis (b : Bool) (H : Inputs n m) := linear (letter b) H
def formula (H : Inputs n m) :=
  read (order m) (expression (axis false H) (axis true H))
def height (H : Inputs n m) :=
  Op.coeff (order m) (evenPart (axis false H) (axis true H)).tr

theorem axis_odd (b : Bool) (H : Inputs n m) : Hom true (axis b H) := by
  intro i j
  exact Grade.sumG (F:=fun a => letter b a * Op.int (H a i j))
    (fun a _ => (Op.basis_odd (plain b a)).mul (Op.int_grade _))

theorem linear_bound {E : Frame m (Slots m)} {k : Nat} (u : Fin m → CO m)
    (c : ∀ a, Cost E k (u a)) (H : Inputs n m) : Bound E k (linear u H) := by
  intro i j
  exact Cost.sumC fun a _ => (c a).mul (Op.int_cost E (H a i j))

theorem axis_step (H : Inputs n m) :
    stepY (axis false H) (axis true H) (Sq.scalar (aux m)) =
      linear (changed m).y H := by
  apply Sq.ext; intro i j
  rw [stepY,Sq.at_add,Sq.scalar_mul]
  change sum (fun a => letter true a * Op.int (H a i j)) (List.finRange m) +
    aux m * sum (fun a => letter false a * Op.int (H a i j)) (List.finRange m) =
    sum (fun a => (letter true a+aux m * letter false a)*Op.int (H a i j)) (List.finRange m)
  rw [← sum_lead,← sum_add]
  apply sum_eq
  intro a _;grind

theorem main_scalar (hn : 2 ≤ n) (H : Inputs n (2*(n-1))) :
    let m := 2*(n-1)
    read (order m) (mainTerm (axis false H) (axis true H)) = Sq.scalar (height H) := by
  let m := 2*(n-1)
  have d : 1+2*(n-2)<m := by unfold m;omega
  have h := Hom.tagged (E:=first m) (W:=changed m)
    (l:=whole m) (axis_odd false H) (axis_odd true H) d
    (Nat.le_of_eq (charge_whole m).symm) (Nat.le_of_eq (charge_whole m).symm) rfl
    (aux_zero m) (linear_bound _ (Cost.first (first m)) H)
    (linear_bound _ (Cost.second (first m)) H)
    (linear_bound _ (Cost.first (changed m)) H)
    (by rw [show (first m).p = aux m from rfl,axis_step];exact linear_bound _ (Cost.second (changed m)) H)
  dsimp only at h
  rw [show (first m).p=aux m from rfl,aux_read,aux_read] at h
  dsimp only
  rw [h]
  apply Sq.ext
  intro i j
  change Op.coeff _ ((traceG (axis false H) (axis true H)) i j) = _
  rw [traceG,Sq.full,Sq.at_scalar,Sq.at_scalar]
  split <;> rfl

theorem central_integer (hn : 2 ≤ n) (H : Inputs n (2*(n-1))) :
    formula H = Sq.scalar (height H) := by
  let X := axis false H
  let Y := axis true H
  have hm := main_scalar hn H
  have e : expression X Y = mainTerm X Y + oddPart X Y := by
    dsimp only [expression,mainTerm]
    rw [show resolvent X Y=evenPart X Y+oddPart X Y from rfl]
    grind
  have z := ((axis_odd false H).opart (axis_odd true H)).kill_odd
    (l:=order (2*(n-1))) (by rw [len_order]; omega)
  change read _ (expression X Y) = _
  rw [e,read_add]
  change read _ (mainTerm (axis false H) (axis true H)) + read _ (oddPart (axis false H) (axis true H)) = _
  rw [z,Semiring.add_zero]
  exact hm

#print axioms main_scalar
#print axioms central_integer
end StarWords
