import ResolventBounds

/-! Coefficient extraction after the first-order change. -/
namespace StarWords
open Lean.Grind MatrixWords.AL
variable {A : Type} {n m : Nat} {X Y : Box n A} {p : Op A}
  {E W : Frame m A} {l : List A} {b : Bool}

def Parity (u : Bool) (f : Form A) := ∀ w, w.length%2 ≠ u.toNat → f w=0

theorem Grade.parity (g : Grade b p) {u : Bool} {f : Form A} (h : Parity u f) :
    Parity (b ^^ u) (p f) := by
  induction g generalizing u f with
  | atom a =>
    intro w e
    apply pick_vanish
    intro i t pe
    have le : w.length = t.length+1 := pe.length_eq
    rw [h t (by cases u <;> simp at * <;> omega),Int.mul_zero]
  | zero => exact fun _ _ => rfl
  | one => simpa
  | add _ _ ih1 ih2 =>
    intro w e;rw [Op.add_act,ih1 h w e,ih2 h w e];rfl
  | neg _ ih =>
    intro w e; rw [Op.neg_act,ih h w e];rfl
  | @mul a c x y _ _ i j =>
    have v := i (j h)
    rw [show (a ^^ c ^^ u)= (a ^^ (c ^^ u)) by cases a <;> cases c <;> cases u <;> decide]
    exact v

theorem Grade.zero_odd (g : Grade true p) (even : l.length%2=0) : Op.coeff l p = 0 := by
  apply g.parity (u:=false) (f:=Op.empty) _ l
  · simp [even]
  · intro w e
    cases w with
    | nil => simp at e
    | cons => rfl

def read (l : List A) (X : Box n A) : Sq n Int :=
  ⟨fun i j => Op.coeff l (X i j)⟩
theorem read_add (l : List A) (X Y : Box n A) :
    read l (X+Y) = read l X + read l Y := rfl
theorem read_sub (l : List A) (X Y : Box n A) :
    read l (X-Y) = read l X - read l Y := rfl

theorem Bound.zero_read {d : Nat} (h : Bound E d X) (deg : d<m)
    (hi : 2*m ≤ charge E.w l) : read l X = 0 := by
  apply Sq.ext
  exact fun i j => (h i j).top_zero l deg hi

theorem Hom.kill_odd (h : Hom true X) (even : l.length%2=0) : read l X = 0 := by
  apply Sq.ext;exact fun i j => (h i j).zero_odd even

theorem Hom.tagged (hx : Hom true X) (hy : Hom true Y)
    (hn : 1+2*(n-2) < m)
    (high : 2*m ≤ charge E.w l) (high' : 2*m ≤ charge W.w l)
    (same : W.p=E.p) (nil : E.p*E.p=0)
    (h : Bound E 1 X) (g : Bound E 0 Y)
    (h' : Bound W 1 X) (g' : Bound W 0 (stepY X Y (Sq.scalar E.p))) :
    let t := Sq.scalar (n:=n) E.p
    read l (t*mainTerm X Y) = read l (t*traceG X Y) := by
  let t := Sq.scalar (n:=n) E.p
  let V := stepY X Y t
  let U := stepX X Y t
  have costY : Bound W 0 (stepY X Y (Sq.scalar W.p)) := by rwa [same]
  have costX : Bound W 1 U := by
    have v := Bound.stepped (E:=W) (by rw [same];exact nil) h' costY hy
    rw [same] at v
    exact v
  have ht : Bound E 0 t := Bound.scalar (Cost.param _)
  have hu : Hom true U := Hom.stepXG E.gp hx hy
  have hv : Hom true V := Hom.stepYG E.gp hx hy
  have van1 : read l (V*defect U V)=0 :=
    (Bound.tagged_low hu hv costX g').zero_read hn high'
  have van2 : read l (Y*defect X Y)=0 := (Bound.tagged_low hx hy h g).zero_read hn high
  have van3 : read l (t*lowTerm X Y)=0 :=
    (ht.mul (Bound.small_terms hx hy h g)).zero_read (by omega) high
  have e : V*defect U V = Y*defect X Y + t*(lowTerm X Y+mainTerm X Y-traceG X Y) :=
    Hom.variation E.gp nil hx hy
  have u : t*(lowTerm X Y+mainTerm X Y-traceG X Y) =
      t*lowTerm X Y + t*mainTerm X Y - t*traceG X Y := by grind
  rw [e,u,read_add,read_sub,read_add,van2,van3] at van1
  dsimp only
  change read l (t*mainTerm X Y) = read l (t*traceG X Y)
  exact calc
    _ = (0+(0+read l (t*mainTerm X Y)-read l (t*traceG X Y)))+read l (t*traceG X Y) := by grind
    _ = _ := by rw [van1];grind

#print axioms Hom.tagged
end StarWords
