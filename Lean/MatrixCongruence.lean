import MatrixIdentityBounds

/-! Matrix arithmetic and simultaneous intertwiners over the integers.
No inverse or field is built into the intertwining condition. -/
namespace CentralWords
open MatrixWords Lean.Grind

abbrev ZM (n : Nat) := Mat n Int
variable {n : Nat} {m a b c d : Int} {A B C D : ZM n}

def diag (x : Fin n → Int) : ZM n := fun i j => if i = j then x i else 0
def scalar (z : Int) : ZM n := diag (fun _ => z)
def inc (A : ZM n) (r : Int) (B : ZM n) : ZM n := fun i j => A i j + r * B i j

infixl:72 " ⬝ " => MatrixWords.mmul

theorem right_factor {α : Type} (z : Int) (f : α → Int) (s : List α) :
    total (fun i => f i * z) s = total f s * z := by
  simp only [Int.mul_comm _ z, tot_scale]

theorem times_diag (A : ZM n) (d : Fin n → Int) (i j : Fin n) :
    (A ⬝ diag d) i j = A i j * d j := by
  unfold mmul
  rw [tot_single _ (indices n) (List.mem_finRange j) (by
    intro k _ hk
    simp [diag, hk])]
  simp [diag]

theorem diag_times (A : ZM n) (d : Fin n → Int) (i j : Fin n) :
    (diag d ⬝ A) i j = d i * A i j := by
  unfold mmul
  rw [tot_single _ (indices n) (List.mem_finRange i) (by
    intro k _ hk
    simp [diag, Ne.symm hk])]
  simp [diag]

@[simp] theorem times_one (A : ZM n) : A ⬝ scalar 1 = A := by
  funext i j
  simp [scalar,times_diag]

@[simp] theorem one_times (A : ZM n) : scalar 1 ⬝ A = A := by
  funext i j
  simp [scalar,diag_times]

theorem comm_scalar (A : ZM n) (c : Int) :
    A ⬝ scalar c = scalar c ⬝ A := by
  funext i j
  simp [scalar,times_diag,diag_times,Int.mul_comm]

theorem assoc (A B C : ZM n) : (A ⬝ B) ⬝ C = A ⬝ (B ⬝ C) := by
  funext i j
  unfold mmul
  simp only [← right_factor, ← tot_scale]
  rw [tot_swap]
  simp only [Int.mul_assoc]

theorem inc_left (A B C : ZM n) (r : Int) :
    inc A r B ⬝ C = inc (A ⬝ C) r (B ⬝ C) := by
  funext i j
  simp only [mmul,inc,Int.add_mul,Int.mul_assoc,tot_add,tot_scale]

theorem inc_right (A B C : ZM n) (r : Int) :
    A ⬝ inc B r C = inc (A ⬝ B) r (A ⬝ C) := by
  funext i j
  unfold mmul inc
  have e : ∀ k, A i k * (r * C k j) = r * (A i k * C k j) := by
    intro k
    grind
  simp only [Int.mul_add, e, tot_add, tot_scale]

def ModEq (m a b : Int) := m ∣ a - b

namespace ModEq
theorem refl (m a : Int) : ModEq m a a := by simp [ModEq]
theorem of_eq (m : Int) (h : a = b) : ModEq m a b := h ▸ refl m a
theorem symm (h : ModEq m a b) : ModEq m b a := by
  unfold ModEq at *
  rw [show b-a = -(a-b) by omega,Int.dvd_neg]
  exact h

theorem trans (h : ModEq m a b) (h' : ModEq m b c) : ModEq m a c := by
  unfold ModEq at *
  rw [show a-c = (a-b)+(b-c) by omega]
  exact Int.dvd_add h h'

theorem add (h : ModEq m a b) (h' : ModEq m c d) : ModEq m (a+c) (b+d) := by
  unfold ModEq at *
  rw [show a+c-(b+d) = (a-b)+(c-d) by omega]
  exact Int.dvd_add h h'

theorem sub (h : ModEq m a b) (h' : ModEq m c d) : ModEq m (a-c) (b-d) := by
  unfold ModEq at *
  rw [show a-c-(b-d) = (a-b)-(c-d) by omega]
  exact Int.dvd_sub h h'

theorem mul (h : ModEq m a b) (h' : ModEq m c d) : ModEq m (a*c) (b*d) := by
  unfold ModEq at *
  rw [show a*c-b*d = (a-b)*c + b*(c-d) by grind]
  exact Int.dvd_add (Int.dvd_mul_of_dvd_left h) (Int.dvd_mul_of_dvd_right h')

theorem sum {α : Type} {f g : α → Int} (s : List α)
    (h : ∀ a ∈ s, ModEq m (f a) (g a)) : ModEq m (total f s) (total g s) := by
  induction s with
  | nil => exact refl _ _
  | cons a s ih =>
    rw [total_cons,total_cons]
    exact (h a (by simp)).add (ih (fun b hb => h b (by simp [hb])))
end ModEq

def Near (m : Int) (A B : ZM n) := ∀ i j, ModEq m (A i j) (B i j)
namespace Near
theorem refl (m : Int) (A : ZM n) : Near m A A := fun _ _ => ModEq.refl _ _
theorem of_eq (m : Int) (h : A = B) : Near m A B := h ▸ refl m A
theorem symm (h : Near m A B) : Near m B A := fun i j => (h i j).symm
theorem trans (h : Near m A B) (h' : Near m B C) : Near m A C :=
  fun i j => (h i j).trans (h' i j)

theorem mul (h : Near m A B) (h' : Near m C D) : Near m (A ⬝ C) (B ⬝ D) := by
  intro i j
  exact ModEq.sum _ (fun k _ => (h i k).mul (h' k j))

theorem inc_self {r : Int} (hr : m ∣ r) (A B : ZM n) : Near m (inc A r B) A := by
  intro i j
  unfold ModEq inc
  rw [show A i j + r * B i j - A i j = r * B i j by omega]
  exact Int.dvd_mul_of_dvd_left hr

theorem factor (h : Near m A B) : ∃ E, A = inc B m E := by
  let E := fun i j => Classical.choose (h i j)
  refine ⟨E,?_⟩
  funext i j
  have t : A i j - B i j = m * E i j := Classical.choose_spec (h i j)
  unfold inc
  omega
end Near

def Natural (p : ZM n → ZM n → ZM n) :=
  ∀ (m : Int) (X Y U V S : ZM n), Near m (X ⬝ S) (S ⬝ U) →
    Near m (Y ⬝ S) (S ⬝ V) → Near m (p X Y ⬝ S) (S ⬝ p U V)

end CentralWords
