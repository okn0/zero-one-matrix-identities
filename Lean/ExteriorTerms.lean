import IntegerStar
import StandardEvaluation

/-! Expand exterior-matrix expressions as finite lists of words
in the slots, retaining their ordinary matrix factors. -/
namespace StarWords
open Lean.Grind MatrixWords
variable {m n : Nat} {A : Type}

theorem Op.int_mul (x y : Int) : (Op.int (x*y) : Op A) = Op.int x * Op.int y := by
  apply Op.ext;intro f s;exact Int.mul_assoc _ _ _
theorem Op.int_sum (f : A → Int) (l : List A) {B : Type} :
    (Op.int (total f l) : Op B) = sum (fun i => Op.int (f i)) l := by
  induction l <;> simp only [total_nil,total_cons,sum_nil,sum_cons,Op.int_zero,Op.int_add, *]

theorem Op.int_comm (x : Int) (u : Op A) : Op.int x*u=u*Op.int x := by
  apply Op.int_prop (P:=fun z => z*u=u*z)
  · grind
  · grind
  · intro a b ha hb;rw [Semiring.left_distrib,Semiring.right_distrib,ha,hb]
  · intro a h;rw [Ring.neg_mul,Ring.mul_neg,h]

theorem sum_join {R B : Type} [Ring R] (l : List A) (f : A → List B) (g : B → R) :
    sum g (l.flatMap f)=sum (fun a => sum g (f a)) l := by
  induction l <;> simp [sum_split, *]

theorem sum_product {R B : Type} [Ring R] (l : List A) (k : List B)
    (f : A → R) (g : B → R) :
    sum f l * sum g k = sum (fun i => sum (fun j => f i * g j) k) l := by
  simp only [sum_lead,sum_last]

namespace SlotList
abbrev Token (m : Nat) := List (Slots m) × Int
abbrev Poly (m : Nat) := List (Token m)

def number : Slots m → Nat
  | some (some (_,i)) => i.val
  | _ => 0
def wedge (l : List (Slots m)) := atoms Op.basis l
def term (X : Family n Int) (u : Token m) : Box n (Slots m) :=
  ⟨fun i j => Op.int (u.2 * matrixWord X (u.1.map number) i j) * wedge u.1⟩
def image (P : Poly m) (X : Family n Int) := sum (term X) P

def join (u v : Token m) : Token m := (u.1++v.1,u.2*v.2)
def prod (P Q : Poly m) : Poly m := P.flatMap fun u => Q.map (join u)
def opp (P : Poly m) : Poly m := P.map fun u => (u.1,-u.2)
def one (m : Nat) : Poly m := [([],1)]
def letters (b : Bool) (m : Nat) : Poly m :=
  (List.finRange m).map fun i => ([Slots.plain b i],1)
def input (m : Nat) (X : Family n Int) : Inputs n m :=
  fun i => ⟨X i.val⟩

theorem term_join (X : Family n Int) (u v : Token m) :
    term X (join u v) = term X u * term X v := by
  apply Sq.ext;intro i j
  rw [Sq.at_mul]
  simp only [term,join,List.map_append,AL.word_append,← tot_scale,Op.int_sum,wedge,
    atoms_join,← sum_last]
  apply sum_eq;intro k _
  rw [show u.2*v.2*(matrixWord X (u.1.map number) i k * matrixWord X (v.1.map number) k j)
    = u.2*matrixWord X (u.1.map number) i k*(v.2*matrixWord X (v.1.map number) k j)
    by grind,Op.int_mul,Semiring.mul_assoc,← Semiring.mul_assoc (Op.int (v.2*_)),
    Op.int_comm (v.2*_) (atoms Op.basis u.1)]
  grind

theorem image_add (P Q : Poly m) (X : Family n Int) : image (P++Q) X=image P X+image Q X :=
  sum_split ..
theorem image_prod (P Q : Poly m) (X : Family n Int) : image (prod P Q) X=image P X*image Q X := by
  simp only [image,prod,sum_join,sum_map,term_join,sum_product]
theorem image_neg (P : Poly m) (X : Family n Int) : image (opp P) X= -image P X := by
  rw [image,opp,sum_map,image,← sum_neg]
  apply sum_eq;intro u _
  apply Sq.ext; intro i j
  simp only [term,Sq.at_neg,Op.int_neg,Ring.neg_mul]

theorem image_one (m : Nat) (X : Family n Int) : image (one m) X=1 := by
  rw [image,one,sum_cons,sum_nil,Semiring.add_zero]
  apply Sq.ext; intro i j
  simp only [term,List.map_nil, matrixWord,Int.one_mul,wedge,atoms,Semiring.mul_one,Sq.at_one]
  split <;> simp

theorem single_letter (X : Family n Int) (a : Nat) (i j : Fin n) :
    matrixWord X [a] i j=X a i j := by
  simp only [matrixWord,mmul]
  rw [tot_single _ (indices _) (List.mem_finRange j)]
  · simp
  · intro t _ h; simp [h]

theorem image_letters (m : Nat) (b : Bool) (X : Family n Int) :
    image (letters b m) X=axis b (input m X) := by
  rw [image,letters,sum_map]
  apply Sq.ext;intro i j
  rw [Sq.at_sum]
  apply sum_eq
  intro a _
  simp only [term,List.map_cons,List.map_nil,single_letter,Int.one_mul,wedge,atoms,
    Semiring.mul_one,number,Slots.plain]
  exact Op.int_comm _ _

end SlotList
#print axioms SlotList.image_prod
end StarWords
