import AlternatingWalks
import GenericCoefficients

/-! Apply the alternating walk formula with the alternating product of
entry weights. The resulting sum is the evaluation of the standard
polynomial with blocks of letters in place of the indeterminates. -/
namespace MatrixWords.AL

variable {n : Nat} {A : Type}

theorem word_append (X : Family n Int) (u v : Word) (i j : Fin n) :
    matrixWord X (u++v) i j =
    total (fun t => matrixWord X u i t * matrixWord X v t j) (List.finRange n) := by
  induction u generalizing i with
  | nil =>
    rw [tot_single _ (indices _) (List.mem_finRange i)]
    · simp [matrixWord]
    · intro t _ ne
      simp [matrixWord,Ne.symm ne]
  | cons a u ih =>
    simp only [List.cons_append,matrixWord,mmul,ih]
    have scaleR (t : Fin n) :
        total (fun z => X a i z * matrixWord X u z t) (List.finRange n) *
            matrixWord X v t j =
        total (fun z => X a i z * matrixWord X u z t * matrixWord X v t j) (List.finRange n) := by
      rw [Int.mul_comm,← tot_scale]
      exact tot_congr (fun _ _ => Int.mul_comm _ _)
    simp only [scaleR,← tot_scale (X a i _)]
    rw [tot_swap]
    apply tot_congr
    intro t _
    exact tot_congr (fun z _ => (Int.mul_assoc _ _ _).symm)

def alternating : Nat → List Word → (Word → Int) → Int
  | 0, _, F => F []
  | d+1, l, F => pick l (fun a s => alternating d s (fun w => F (a++w)))

theorem alt_scale (d : Nat) (l : List Word) (c : Int) (F : Word → Int) :
    alternating d l (fun w => c*F w) = c*alternating d l F := by
  induction d generalizing l F with
  | zero => rfl
  | succ d ih =>
    rw [alternating,alternating,← pick_scale]
    exact pick_agree _ _ _ (fun a s _ => ih s (fun w => F (a++w)))

theorem alt_total (d : Nat) (l : List Word) (u : List A) (F : A → Word → Int) :
    alternating d l (fun w => total (fun x => F x w) u) =
      total (fun x => alternating d l (F x)) u := by
  induction d generalizing l F with
  | zero => rfl
  | succ d ih =>
    simp only [alternating]
    rw [pick_total]
    exact pick_agree _ _ _ (fun a s _ => ih s (fun x w => F x (a++w)))

def wedge (X : Family n Int) : Steps n → List Word → Int
  | [], _ => 1
  | (i,j)::v, l => pick l (fun a s => matrixWord X a i j * wedge X v s)

theorem wedge_skew (X : Family n Int) (l : List Word) :
    Skew (fun v => wedge X v l) := by
  intro u
  induction u generalizing l with
  | nil =>
    rintro ⟨i,j⟩ ⟨s,t⟩ v
    simp only [List.nil_append,wedge,← pick_scale]
    apply Eq.trans (pick_twice l (fun a b r =>
      matrixWord X a i j * (matrixWord X b s t * wedge X v r)))
    congr 1
    apply pick_agree
    intro a r _
    apply pick_agree
    intro b r' _
    ac_rfl
  | cons p u ih =>
    obtain ⟨i,j⟩ := p
    intro a b v
    simp only [List.cons_append,wedge,← pick_neg]
    apply pick_agree
    intro x s _
    have eq := ih s a b v
    dsimp only at eq ⊢
    rw [eq,Int.mul_neg]

theorem standard_eval (X : Family n Int) (d : Nat) (l : List Word) (i j : Fin n) :
    alternating d l (fun w => matrixWord X w i j) =
    paths d i j (fun v => wedge X v l) [] := by
  induction d generalizing l i with
  | zero =>
    by_cases eq : i=j <;> simp [eq,paths,matrixWord,wedge,alternating]
  | succ d ih =>
    have step (z : Fin n) :
        paths d z j (front (i,z) (fun v => wedge X v l)) [] =
        pick l (fun a s => matrixWord X a i z *
          alternating d s (fun w => matrixWord X w z j)) := by
      let H := fun (a : Word) (s : List Word) (u : Steps n) =>
        matrixWord X a i z * wedge X u s
      apply Eq.trans (paths_pick d z j l H [])
      apply pick_agree
      intro a s _
      rw [ih]
      exact paths_scale _ _ _ _ (fun v => wedge X v s) _
    simp only [alternating,paths,step]
    rw [pick_total]
    apply pick_agree
    intro a s _
    simp only [word_append]
    rw [alt_total d s _ (fun z w => matrixWord X a i z * matrixWord X w z j)]
    exact tot_congr (fun z _ => alt_scale d s _ (fun w => matrixWord X w z j))

theorem standard_identity (X : Family n Int) (l : List Word) (i j : Fin n) :
    alternating (2*n) l (fun w => matrixWord X w i j) = 0 :=
  (standard_eval _ _ _ _ _).trans (alternating_walks (wedge_skew X l) _ _ _)

#print axioms word_append
#print axioms wedge_skew
#print axioms standard_identity
end MatrixWords.AL
