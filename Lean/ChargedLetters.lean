import TraceVariation

/-! Only the main letters are charged. The two auxiliary letters used
for the square-zero parameter have charge zero. -/
namespace StarWords
open Lean.Grind MatrixWords.AL
variable {A B : Type} {x y : Op A} {a b : Nat} {w : A → Nat}

def charge (w : A → Nat) (l : List A) := (l.map w).sum
def Supported (w : A → Nat) (a : Nat) (f : Form A) :=
  ∀ l : List A, a < charge w l → f l = 0
def Order (w : A → Nat) (b : Nat) (x : Op A) :=
  ∀ a f, Supported w a f → Supported w (b+a) (x f)

theorem charge_perm {l k : List A} (w : A → Nat) (pe : l.Perm k) :
    charge w l = charge w k := by
  unfold charge
  induction pe with
  | nil => rfl
  | cons _ pe ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h g => exact h.trans g

namespace Order

theorem zero : Order w a 0 := fun _ _ _ _ _ => rfl
theorem one : Order w 0 1 := fun k f h l lt => h l (by omega)
theorem add (h : Order w a x) (k : Order w a y) : Order w a (x+y) := by
  intro d f hf l e
  rw [Op.add_act,h d f hf l e,k d f hf l e];rfl
theorem neg (h : Order w a x) : Order w a (-x) := by
  intro d f hf l e
  rw [Op.neg_act,h d f hf l e];rfl
theorem inc (h : Order w a x) (le : a ≤ b) : Order w b x := by
  intro d f hf l e
  exact h d f hf l (by omega)
theorem mul (h : Order w a x) (k : Order w b y) : Order w (a+b) (x*y) := by
  intro d f hf l e
  exact h _ _ (k d f hf) l (by omega)
theorem atom (z : A → Int) (h : ∀ i, a < w i → z i=0) : Order w a (Op.gen z) := by
  intro d f hf l e
  apply pick_vanish
  intro i t pe
  by_cases bad : a < w i
  · rw [h i bad];omega
  have eq : charge w l = w i + charge w t := by
    rw [charge_perm w pe]
    simp [charge]
  rw [hf t (by omega)]
  exact Int.mul_zero _

theorem vanish (h : Order w a x) (l : List A) (e : a < charge w l) : Op.coeff l x = 0 :=
  h 0 Op.empty (by
    intro k v
    cases k with
    | nil => exact False.elim ((Nat.lt_irrefl 0) v)
    | cons => rfl) l (by omega)
end Order

def atoms (Y : B → Op A) : List B → Op A
  | [] => 1
  | a::l => Y a * atoms Y l

theorem atoms_join (Y : B → Op A) (l r : List B) :
    atoms Y (l++r) = atoms Y l * atoms Y r := by
  induction l <;> simp [atoms,Semiring.one_mul,Semiring.mul_assoc, *]

theorem atoms_grade {Y : B → Op A} (h : ∀ i, Grade true (Y i)) (l : List B) :
    ∃ t, Grade t (atoms Y l) := by
  induction l with
  | nil => exact ⟨false,.one⟩
  | cons i l ih =>
    obtain ⟨t,e⟩ := ih
    exact ⟨_,(h i).mul e⟩

theorem atoms_skew {Y : B → Op A} (h : ∀ i, Grade true (Y i)) (f : Form A) (l : List A) :
    Skew (fun s => atoms Y s f l) := by
  intro p i j q
  have e : atoms Y (p++i::j::q) = -atoms Y (p++j::i::q) := by
    rw [atoms_join,atoms_join]
    simp only [atoms]
    rw [← Semiring.mul_assoc (Y i),(h i).odd (h j)]
    grind
  dsimp only
  rw [e,Op.neg_act]

theorem atoms_tall {m : Nat} {Y : Fin m → Op A} (h : ∀ i, Grade true (Y i))
    (l : List (Fin m)) (lt : m < l.length) : atoms Y l = 0 := by
  apply Op.ext
  intro f s
  rw [Op.zero_act]
  apply Classical.byContradiction
  intro nz
  have nd := (atoms_skew h f s).nodup nz
  have le := bound_distinct nd (r:=List.finRange m) (fun i _ => List.mem_finRange i)
  rw [List.length_finRange] at le
  omega

theorem atoms_bound {m : Nat} {Y : Fin m → Op A} (h : ∀ i, Grade true (Y i))
    (hy : ∀ i, Order w 1 (Y i)) (l : List (Fin m)) : Order w m (atoms Y l) := by
  by_cases tall : m < l.length
  · rw [atoms_tall h l tall];exact .zero
  have z : Order w l.length (atoms Y l) := by
    clear tall
    induction l with
    | nil => exact .one
    | cons i l ih =>
      rw [atoms,List.length_cons,Nat.add_comm]
      exact (hy i).mul ih
  exact z.inc (by omega)


/-- Use at most d generators from the first list. The second list
consists of m mutually anticommuting generators of charge one.
The even parameter costs nothing. -/
structure Frame (m : Nat) (A : Type) where
  w : A → Nat
  p : Op A
  x : Fin m → Op A
  y : Fin m → Op A
  gp : Grade false p
  gx : ∀ i, Grade true (x i)
  gy : ∀ i, Grade true (y i)
  cp : Order w 0 p
  cx : ∀ i, Order w 1 (x i)
  cy : ∀ i, Order w 1 (y i)

variable {m : Nat} {E : Frame m A}
inductive Cost (E : Frame m A) : Nat → Op A → Prop where
  | unit : Cost E 0 1
  | zero {d} : Cost E d 0
  | left {d u} (i) : Cost E d u → Cost E (1+d) (E.x i * u)
  | right {d u} (i) : Cost E d u → Cost E d (E.y i * u)
  | tag {d u} : Cost E d u → Cost E d (E.p * u)
  | inc {a b u} : Cost E a u → a ≤ b → Cost E b u
  | add {d u v} : Cost E d u → Cost E d v → Cost E d (u+v)
  | neg {d u} : Cost E d u → Cost E d (-u)

namespace Cost
theorem first (E : Frame m A) (i) : Cost E 1 (E.x i) := by
  simpa only [Semiring.mul_one] using (left (E:=E) i unit)
theorem second (E : Frame m A) (i) : Cost E 0 (E.y i) := by
  simpa only [Semiring.mul_one] using (right (E:=E) i unit)
theorem param (E : Frame m A) : Cost E 0 E.p := by
  simpa only [Semiring.mul_one] using (tag (E:=E) unit)
theorem sub (h : Cost E a x) (k : Cost E a y) : Cost E a (x-y) := by
  rw [Ring.sub_eq_add_neg];exact h.add k.neg
theorem sumC {F : B → Op A} {l : List B} (h : ∀ i ∈ l, Cost E a (F i)) :
    Cost E a (sum F l) := sum_closed zero add h

theorem mul (h : Cost E a x) (k : Cost E b y) : Cost E (a+b) (x*y) := by
  induction h with
  | unit => rw [Semiring.one_mul,Nat.zero_add];exact k
  | zero => rw [Semiring.zero_mul];exact zero
  | left i _ ih => rw [Semiring.mul_assoc,Nat.add_assoc];exact left i ih
  | right i _ ih => rw [Semiring.mul_assoc];exact right i ih
  | tag _ ih => rw [Semiring.mul_assoc];exact tag ih
  | inc _ le ih => exact ih.inc (by omega)
  | add _ _ ih ih' => rw [Semiring.right_distrib];exact ih.add ih'
  | neg _ ih => rw [Ring.neg_mul];exact ih.neg

theorem bounded_aux (h : Cost E a x) (l : List (Fin m)) :
    Order E.w (a+m) (atoms E.y l * x) := by
  induction h generalizing l with
  | unit =>
    rw [Semiring.mul_one,Nat.zero_add]
    exact atoms_bound E.gy E.cy l
  | zero => rw [Semiring.mul_zero];exact .zero
  | left i _ ih =>
    obtain ⟨b,hb⟩ := atoms_grade E.gy l
    rw [← Semiring.mul_assoc,hb.commute (E.gx i),Nat.add_assoc]
    split
    · rw [Ring.neg_mul,Semiring.mul_assoc]
      exact ((E.cx i).mul (ih l)).neg
    · rw [Semiring.mul_assoc]
      exact (E.cx i).mul (ih l)
  | right i _ ih =>
    have e := ih (l++[i])
    rw [atoms_join,atoms,atoms,Semiring.mul_one,Semiring.mul_assoc] at e
    exact e
  | tag _ ih =>
    obtain ⟨b,hb⟩ := atoms_grade E.gy l
    rw [← Semiring.mul_assoc,← E.gp.even hb,Semiring.mul_assoc]
    exact (E.cp.mul (ih l)).inc (by omega)
  | inc _ _ ih => exact (ih l).inc (by omega)
  | add _ _ ih ih' =>
    rw [Semiring.left_distrib];exact (ih l).add (ih' l)
  | neg _ ih => rw [Ring.mul_neg];exact (ih l).neg

theorem bounded (h : Cost E a x) : Order E.w (a+m) x := by
  simpa only [atoms,Semiring.one_mul] using h.bounded_aux []

theorem top_zero (h : Cost E a x) (l : List A)
    (deg : a < m) (hi : 2*m ≤ charge E.w l) : Op.coeff l x = 0 :=
  h.bounded.vanish l (by omega)
end Cost
#print axioms Cost.top_zero
end StarWords
