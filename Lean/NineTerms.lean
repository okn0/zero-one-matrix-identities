import SlotWords

/-! The integral formula. The types check the degrees of all nine products. -/
namespace CentralWords
open MatrixWords

def point (u a b c d v : Int) : Slot → Int
  | .u => u
  | .a => a
  | .b => b
  | .c => c
  | .d => d
  | .v => v

def nine : Slots 10 :=
  let a := Slots.var .a
  let b := Slots.var .b
  let c := Slots.var .c
  let d := Slots.var .d
  let A := a-b
  let B := a-c
  let C := a-d
  let D := b-c
  let E := b-d
  let F := c-d
  let H := B+E
  let L := fun i => (Slots.var i-b)*(Slots.var i-c)*(Slots.var i-d)
  let M := fun i => (Slots.var i-a)*(Slots.var i-c)*(Slots.var i-d)
  let N := fun i => (Slots.var i-a)*(Slots.var i-b)*(Slots.var i-d)
  let O := fun i => (Slots.var i-a)*(Slots.var i-b)*(Slots.var i-c)
  L .u*(D*E*F*(A+(B+B)+C))*L .v - M .u*(B*E*F*H)*L .v -
    M .u*(B*C*D*F)*M .v + N .u*(B*C*E*F)*L .v - N .u*(C*D*(A*B+E*F))*M .v -
    N .u*(A*C*D*E)*N .v + O .u*(A*B*C*E)*M .v - O .u*(A*B*E*H)*N .v +
    O .u*(A*B*D*(C+(E+E)+F))*O .v

theorem word_degrees_nine (t : Term) (ht : t ∈ nine.terms) :
    (toWord t.1).count 0 = 10 ∧ (toWord t.1).count 1 = 5 ∧
    (toWord t.1).length = 15 := by
  have h := word_degrees t.1
  rw [nine.homogeneous t ht] at h
  exact h

def P (u a b c d v : Int) : Int :=
  let A:=a-b
  let B:=a-c
  let C:=a-d
  let D:=b-c
  let E:=b-d
  let F:=c-d
  let H:=B+E
  let L:=fun x => (x-b)*(x-c)*(x-d)
  let M:=fun x => (x-a)*(x-c)*(x-d)
  let N:=fun x => (x-a)*(x-b)*(x-d)
  let O:=fun x => (x-a)*(x-b)*(x-c)
  L u*(D*E*F*(A+(B+B)+C))*L v - M u*(B*E*F*H)*L v - M u*(B*C*D*F)*M v +
  N u*(B*C*E*F)*L v - N u*(C*D*(A*B+E*F))*M v - N u*(A*C*D*E)*N v +
  O u*(A*B*C*E)*M v - O u*(A*B*E*H)*N v + O u*(A*B*D*(C+(E+E)+F))*O v

theorem nine_equation (u a b c d v : Int) :
    nine.atPoint (point u a b c d v) = P u a b c d v := by
  rfl

end CentralWords
