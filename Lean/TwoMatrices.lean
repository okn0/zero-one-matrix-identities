import MatrixIdentityBounds

/-! An interface to the two-variable degree question using two actual
square arrays and lists of Boolean letters. The definitions in the
first section use ordinary finite sums, separately from MatrixWords. -/
namespace TwoMatrices
open Lean.Grind
variable {n D : Nat} {K : Type} [CommRing K]

abbrev Square (n : Nat) (K : Type) := Fin n → Fin n → K
abbrev Monomial := List Bool

/-- false selects X, true selects Y. The empty word evaluates to I. -/
def product (X Y : Square n K) : Monomial → Square n K
  | [] => fun i j => if i=j then 1 else 0
  | a :: t => fun i j =>
    ((List.finRange n).map (fun h =>
      (if a then Y else X) i h * product X Y t h j)).sum

def polynomial (support : List Monomial) (c : Monomial → K)
    (X Y : Square n K) (i j : Fin n) : K :=
  (support.map (fun w => c w * product X Y w i j)).sum

def bits (X : Square n K) := ∀ i j, X i j = 0 ∨ X i j = 1

/-- Specifying a predicate on pairs allows all pairs or just binary pairs. -/
def RelationThrough (test : Square n K → Square n K → Prop) (D : Nat) :=
  ∃ (S : List Monomial) (c : Monomial → K),
    S.Nodup ∧ (∀ w ∈ S, w.length ≤ D) ∧ (∃ w ∈ S, c w ≠ 0) ∧
    ∀ X Y, test X Y → ∀ i j, polynomial S c X Y i j = 0

def LeastDegree (test : Square n K → Square n K → Prop) (d : Nat) :=
  RelationThrough test d ∧ ∀ e, RelationThrough test e → d ≤ e

open MatrixWords

def encode (w : Monomial) : Word := w.map (fun a => if a then 1 else 0)
def decode (w : Word) : Monomial := w.map (fun a => a == 1)

@[simp] theorem decoded (w : Monomial) : decode (encode w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simpa [encode,decode] using ih

theorem encoded {w : Word} (h : ∀ a ∈ w, a < 2) : encode (decode w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h0 := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    have e : a = 0 ∨ a = 1 := by omega
    rcases e with rfl|rfl <;> simpa [encode,decode] using ht

theorem total_sum {A : Type} (f : A → K) (s : List A) :
    total f s = (s.map f).sum := by
  induction s with
  | nil => rfl
  | cons x s ih => rw [total_cons, List.map_cons, List.sum_cons, ih]

theorem product_agrees (X : Family n K) (w : Monomial) (i j : Fin n) :
    matrixWord X (encode w) i j = product (X 0) (X 1) w i j := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    change matrixWord X ((if b then 1 else 0) :: encode w) i j = _
    rw [matrixWord,mmul,total_sum,product]
    apply congrArg List.sum
    apply List.map_congr_left
    intro h _
    rw [ih]
    cases b <;> rfl

theorem mapped_agrees (S : List Monomial) (c : Monomial → K) (X : Family n K)
    (i j : Fin n) :
    evaluate (S.map encode) (fun v => c (decode v)) X i j =
    polynomial S c (X 0) (X 1) i j := by
  rw [evaluate,tot_map,total_sum,polynomial]
  simp only [decoded,product_agrees]

theorem support_agrees {L : List Word} (alpha : Alphabet 2 L)
    (c : Word → K) (X : Family n K) (i j : Fin n) :
    polynomial (L.map decode) (fun w => c (encode w)) (X 0) (X 1) i j =
    evaluate L c X i j := by
  rw [polynomial,List.map_map,evaluate,total_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  simp only [Function.comp_apply,← product_agrees,encoded (alpha w hw)]

theorem support_unique {L : List Word} (alpha : Alphabet 2 L)
    (nd : L.Nodup) : (L.map decode).Nodup := by
  induction L with
  | nil => simp
  | cons v L ih =>
    obtain ⟨hv,hn⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun w hw => alpha w (by simp [hw])) hn⟩
    intro bad
    obtain ⟨w,hw,e⟩ := List.mem_map.mp bad
    have h := congrArg encode e
    rw [encoded (alpha w (by simp [hw])),encoded (alpha v (by simp))] at h
    exact hv (h ▸ hw)

theorem relation_iff {test : Square n K → Square n K → Prop}
    {P : List Word → (Word → K) → Prop}
    (link : ∀ (L : List Word) (c : Word → K), Alphabet 2 L →
      (P L c ↔ ∀ (X : Family n K), test (X 0) (X 1) →
        ∀ i j, evaluate L c X i j = 0)) :
    RelationThrough test D ↔ HasIdentity P 2 D := by
  constructor
  · rintro ⟨S,c,nd,len,⟨w,hw,nz⟩,pi⟩
    have alpha : Alphabet 2 (S.map encode) := by
      intro v hv
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
      intro t ht
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
      cases a <;> decide
    refine ⟨S.map encode,fun v => c (decode v),nodup_apply nd
      (fun x y h => by simpa using congrArg decode h),alpha,?_,
      ⟨encode w,List.mem_map.mpr ⟨w,hw,rfl⟩,by simpa⟩,(link _ _ alpha).mpr ?_⟩
    · intro v hv
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
      simpa [encode] using len b hb
    · intro X ok i j
      rw [mapped_agrees]
      exact pi _ _ ok i j
  · rintro ⟨L,c,nd,alpha,len,⟨w,hw,nz⟩,pi⟩
    refine ⟨L.map decode,fun x => c (encode x),support_unique alpha nd,?_,
      ⟨decode w,List.mem_map.mpr ⟨w,hw,rfl⟩,?_⟩,?_⟩
    · intro v hv
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
      simpa [decode] using len b hb
    · simpa only [encoded (alpha w hw)]
    · intro X Y ok i j
      let Z : Family n K := fun a => if a=0 then X else Y
      change polynomial _ _ (Z 0) (Z 1) i j = _
      rw [support_agrees alpha c Z]
      exact (link _ _ alpha).mp pi Z ok i j

theorem all_iff :
    RelationThrough (fun _ _ : Square n K => True) D ↔
      HasIdentity (ScalarIdentity (K:=K) n) 2 D := by
  apply relation_iff
  intro L c _
  exact ⟨fun h X _ => h X, fun h X => h X trivial⟩

theorem binary_iff :
    RelationThrough (fun X Y : Square n K => bits X ∧ bits Y) D ↔
      HasIdentity (Binary.BinaryIdentity (K:=K) n) 2 D := by
  apply relation_iff
  intro L c alpha
  constructor
  · intro pi X h i j
    let Z : Family n K := fun a => if a=0 then X 0 else X 1
    have hz : ∀ a i j, Z a i j = 0 ∨ Z a i j = 1 := by
      intro a i j
      dsimp only [Z]
      split
      · exact h.1 i j
      · exact h.2 i j
    rw [← support_agrees alpha c X]
    change polynomial _ _ (Z 0) (Z 1) i j = _
    rw [support_agrees alpha c Z]
    exact pi Z hz i j
  · exact fun h X hx => h X ⟨hx 0,hx 1⟩

/-- The minimum for two letters over K, with a simultaneous lower
bound even if only 0-1 pairs are tested. No parameters other than
a nontrivial commutative ring and a positive matrix order. -/
theorem thom (hne : (1:K) ≠ 0) (hn : 1 ≤ n) :
    ∃ k m z b, 2^k ≤ n ∧ n < 2^(k+1) ∧ 2^(m-1) < 2*n ∧ 2*n ≤ 2^m ∧
      LeastDegree (fun X Y : Square n K => bits X ∧ bits Y) z ∧
      LeastDegree (fun _ _ : Square n K => True) b ∧
      (k+1)*n < 4096*z ∧ z ≤ b ∧ b ≤ 2*n*m ∧ 2*n*m ≤ 4*((k+1)*n) := by
  obtain ⟨k,m,z,b,g,lo,hi,low,high,hz,hb,_,lb,zle,ble,gle⟩ :=
    all_orders hne (q:=2) (by decide) hn
  have zmin : LeastDegree (fun X Y : Square n K => bits X ∧ bits Y) z :=
    ⟨binary_iff.mpr hz.1,fun e he => hz.2 e (binary_iff.mp he)⟩
  have bmin : LeastDegree (fun _ _ : Square n K => True) b :=
    ⟨all_iff.mpr hb.1,fun e he => hb.2 e (all_iff.mp he)⟩
  refine ⟨k,m,z,b,lo,hi,low,high,zmin,bmin,lb,zle,Nat.le_trans ble gle,?_⟩
  have cap : m ≤ k+2 := by
    apply Classical.byContradiction
    intro h
    have e : k+2 ≤ m-1 := by omega
    have x : 2^(k+2) ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide) e
    rw [Nat.pow_succ] at x
    omega
  have hc : m ≤ 2*(k+1) := by omega
  calc
    2*n*m ≤ 2*n*(2*(k+1)) := Nat.mul_le_mul_left _ hc
    _ = 4*((k+1)*n) := by grind

attribute [local instance] Ring.intCast

/-- One test is a signed entry of an ordinary pair of 0-1 arrays. -/
structure Test (n : Nat) where
  x : Square n Int
  y : Square n Int
  row : Fin n
  col : Fin n
  sign : Int
  binaryX : bits x
  binaryY : bits y
  unit : sign = 1 ∨ sign = -1

def read (S : List Monomial) (c : Monomial → K) (t : Test n) : K :=
  (Int.cast t.sign : K) * polynomial S c
    (fun i j => Int.cast (t.x i j)) (fun i j => Int.cast (t.y i j)) t.row t.col

def restrictTest (t : Binary.Probe n) : Test n :=
  ⟨t.M 0,t.M 1,t.row,t.col,t.sign,t.binary 0,t.binary 1,t.unit⟩

/-- The list of pairs and signs can be fixed before the ring and
coefficients are supplied. A repeated test means repeated addition. -/
theorem universal {k : Nat} {S : List Monomial} {w : Monomial}
    (h : 2^k ≤ n) (size : 4096*D ≤ (k+1)*n)
    (nd : S.Nodup) (len : ∀ v ∈ S, v.length ≤ D) (hw : w ∈ S) :
    ∃ tests : List (Test n), ∀ (R : Type) [CommRing R] (c : Monomial → R),
      (tests.map (read S c)).sum = c w := by
  have al : Alphabet 2 (S.map encode) := by
    intro v hv
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
    intro t ht
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
    cases a <;> decide
  have first : (S.map encode).Nodup := nodup_apply nd
    (fun x y e => by simpa using congrArg decode e)
  have small : Limited D (S.map encode) := by
    intro v hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    simpa [encode] using len b hb
  obtain ⟨ts,cert⟩ := Binary.recover_coefficient (by decide) h size first al small
    (List.mem_map.mpr ⟨w,hw,rfl⟩)
  refine ⟨ts.map restrictTest,?_⟩
  intro R _ c
  have eq := cert R (fun v => c (decode v))
  simp only [total_sum, decoded] at eq
  rw [List.map_map, ← eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [Binary.measurement,mapped_agrees]
  rfl

#print axioms all_iff
#print axioms binary_iff
#print axioms thom
#print axioms universal
end TwoMatrices
