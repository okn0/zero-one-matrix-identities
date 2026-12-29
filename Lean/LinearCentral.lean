import TwoColours
import UniversalScalar

/-! Integral scalarity, an explicit nonzero evaluation in characteristic
zero, and degree 4n-4. All statements concern the same word list. -/
namespace StarWords
open Lean.Grind MatrixWords
attribute [local instance] Ring.intCast
variable {K : Type} [CommRing K] {m n : Nat}

def special (n : Nat) := SlotList.polynomial (2*(n-1))
def observe (P : WordList) (i j : Fin n) : Sparse (Edge (Fin n)) Int :=
  P.flatMap fun t => (expand i j t.1).map (fun es => (es,t.2))

theorem observe_value (x : Edge (Fin n) → K) (P : WordList) (i j : Fin n) :
    CentralWords.valOver x (observe P i j) = StarWords.evaluate P (asFamily x) i j := by
  unfold CentralWords.valOver observe StarWords.evaluate
  rw [tot_join]
  apply tot_congr
  intro t _
  rw [tot_map]
  simp only [tot_scale,word_expansion]

theorem transfer (hn : 2 ≤ n) (X : Family n K) (p i j : Fin n) :
    StarWords.evaluate (special n) X i j =
    if i=j then StarWords.evaluate (special n) X p p else 0 := by
  let x : Edge (Fin n) → K := fun e => X e.sym e.src e.dst
  change StarWords.evaluate (special n) (asFamily x) i j =
    if i=j then StarWords.evaluate (special n) (asFamily x) p p else 0
  rw [← observe_value,← observe_value]
  split
  · rename_i e
    apply CentralWords.transfer_eq
    intro y
    rw [observe_value,observe_value,special,SlotList.represents,SlotList.represents,
      central_integer hn]
    simp [e]
  · rename_i ne
    apply CentralWords.transfer_zero
    intro y
    rw [observe_value,special,SlotList.represents,central_integer hn]
    simp [ne]

def family (H : Inputs n m) : Family n Int :=
  fun a i j => if ha : a<m then H ⟨a,ha⟩ i j else 0

theorem family_input (H : Inputs n m) : SlotList.input m (family H) = H := by
  funext i;apply Sq.ext;intro j k
  simp [SlotList.input,family,i.isLt]

theorem ev_cast (P : WordList) (X : Family n Int) (i j : Fin n) :
    (Int.cast (StarWords.evaluate P X i j) : K)=
      StarWords.evaluate P (Binary.castFamily K X) i j := by
  unfold StarWords.evaluate
  rw [Binary.cast_total]
  apply tot_congr
  intro t _
  rw [Int.cast_id,Ring.intCast_mul,Binary.cast_word]

theorem tested (hn : 2 ≤ n) (K : Type) [CommRing K] :
    ∃ X : Family n K, ∀ i j,
      StarWords.evaluate (special n) X i j = if i=j then Int.cast (Star.value n) else 0 := by
  obtain ⟨H,h,_⟩ := integer_example hn
  refine ⟨Binary.castFamily K (family H),?_⟩
  intro i j
  rw [← ev_cast,special,SlotList.represents,family_input,h,Sq.at_scalar]
  split <;> simp [Ring.intCast_zero]

def Central (P : WordList) (n : Nat) (K : Type) [CommRing K] :=
  (∀ X : Family n K, ∃ c : K, ∀ i j,
     StarWords.evaluate P X i j = if i=j then c else 0) ∧
  (∃ (X : Family n K) (i : Fin n), StarWords.evaluate P X i i ≠ 0)

theorem linear_central_integral (hn : 2 ≤ n) :
    Twice (2*(n-1)) (special n) ∧
    (∀ t ∈ special n, t.1.length=4*n-4) ∧
    (∀ (K : Type) [CommRing K], ∀ X : Family n K, ∃ c : K, ∀ i j,
      StarWords.evaluate (special n) X i j = if i=j then c else 0) ∧
    (∀ (K : Type) [CommRing K], ∃ X : Family n K, ∀ i j,
      StarWords.evaluate (special n) X i j =
         if i=j then Int.cast ((n:Int)*(n-1)*Star.factorial (2*n-4)) else 0) := by
  have d : Twice (2*(n-1)) (special n) := SlotList.degree _
  refine ⟨d,?_,?_,tested hn⟩
  · intro t ht
    rw [(d t ht).1]
    omega
  · intro K _ X
    let p : Fin n := ⟨0,by omega⟩
    exact ⟨_,transfer hn X p⟩

theorem linear_central (hn : 2 ≤ n) (K : Type) [CommRing K] [IsCharP K 0] :
    Twice (2*(n-1)) (special n) ∧ (∀ t ∈ special n, t.1.length=4*n-4) ∧
      Central (special n) n K := by
  obtain ⟨a,b,c,_⟩ := linear_central_integral hn
  obtain ⟨X,h⟩ := tested hn K
  let i : Fin n := ⟨0,by omega⟩
  refine ⟨a,b,c K,X,i,?_⟩
  rw [h i i,if_pos rfl]
  intro z
  have v := (IsCharP.intCast_eq_zero_iff 0 (α:=K) (Star.value n)).mp z
  have pos := Star.value_pos hn
  simp at v;omega

#print axioms linear_central_integral
#print axioms linear_central
end StarWords
