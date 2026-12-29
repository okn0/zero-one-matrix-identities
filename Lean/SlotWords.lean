import LiftDiagonal

/-! A homogeneous expression in six commuting slots. The translation
uses the five intervening copies of Y and ordinary words in X,Y. -/
namespace CentralWords
open MatrixWords Lean.Grind

inductive Slot where
  | u | a | b | c | d | v
deriving DecidableEq, Repr

abbrev Term := List Slot × Int

inductive Slots : Nat → Type where
  | var (i : Slot) : Slots 1
  | add {r} (s t : Slots r) : Slots r
  | neg {r} (s : Slots r) : Slots r
  | mul {r s} (f : Slots r) (g : Slots s) : Slots (r+s)

namespace Slots
variable {r s : Nat}
instance : Add (Slots r) := ⟨add⟩
instance : Neg (Slots r) := ⟨neg⟩
instance : Sub (Slots r) := ⟨fun a b => add a (neg b)⟩
instance : HMul (Slots r) (Slots s) (Slots (r+s)) := ⟨mul⟩

def atPoint (x : Slot → Int) : {r : Nat} → Slots r → Int
  | _, .var i => x i
  | _, .add f g => f.atPoint x + g.atPoint x
  | _, .neg f => -(f.atPoint x)
  | _, .mul f g => f.atPoint x * g.atPoint x

def terms : {r : Nat} → Slots r → List Term
  | _, .var i => [([i],1)]
  | _, .add f g => f.terms ++ g.terms
  | _, .neg f => f.terms.map (fun (l,z) => (l,-z))
  | _, .mul f g => f.terms.flatMap fun (l,z) => g.terms.map fun (h,w) => (l++h,z*w)

theorem homogeneous (f : Slots r) (t : Term) (ht : t ∈ f.terms) :
    t.1.length = r := by
  induction f generalizing t with
  | var i =>
    simp [terms] at ht
    subst t
    rfl
  | add f g ih ig =>
    rw [terms,List.mem_append] at ht
    exact ht.elim (ih t) (ig t)
  | neg f ih =>
    rw [terms] at ht
    obtain ⟨⟨l,z⟩,hl,rfl⟩ := List.mem_map.mp ht
    exact ih (l,z) hl
  | mul f g ih ig =>
    rw [terms] at ht
    obtain ⟨⟨l,z⟩,hl,h⟩ := List.mem_flatMap.mp ht
    obtain ⟨⟨b,u⟩,hb,rfl⟩ := List.mem_map.mp h
    change (l++b).length = _
    rw [List.length_append]
    have t1 := ih (l,z) hl
    have t2 := ig (b,u) hb
    dsimp only at t1 t2
    rw [t1,t2]

def powers (x : Slot → Int) (l : List Slot) :=
  x .u ^ l.count .u * x .a ^ l.count .a * x .b ^ l.count .b *
    x .c ^ l.count .c * x .d ^ l.count .d * x .v ^ l.count .v

theorem powers_append (x : Slot → Int) (l h : List Slot) :
    powers x (l++h) = powers x l * powers x h := by
  simp only [powers,List.count_append,Int.pow_add]
  ac_rfl

theorem point_sum (x : Slot → Int) (f : Slots r) :
    total (fun t => t.2 * powers x t.1) f.terms = f.atPoint x := by
  induction f with
  | var i =>
    simp only [terms,atPoint,total_cons,total_nil,Int.one_mul,Int.add_zero]
    cases i <;> simp [powers,Int.pow_zero,Int.pow_one]
  | add f g ih ig =>
    rw [terms,atPoint,tot_append,ih,ig]
  | neg f ih =>
    rw [terms,atPoint,tot_map]
    simp only [Int.neg_mul, AL.tot_neg, ih]
  | mul f g ih ig =>
    rw [terms,atPoint,tot_join,← ih,← ig,← right_factor]
    apply tot_congr
    rintro ⟨l,z⟩ _
    rw [tot_map,← tot_scale]
    apply tot_congr
    rintro ⟨h,w⟩ _
    dsimp only
    rw [powers_append]
    ac_rfl
end Slots

def word5 (u a b c d v : Nat) : Word :=
  List.replicate u 0 ++ 1 :: (List.replicate a 0 ++ 1 ::
    (List.replicate b 0 ++ 1 :: (List.replicate c 0 ++ 1 ::
      (List.replicate d 0 ++ 1 :: List.replicate v 0))))

def toWord (l : List Slot) : Word :=
  word5 (l.count .u) (l.count .a) (l.count .b) (l.count .c) (l.count .d) (l.count .v)

theorem slot_count (l : List Slot) :
    l.count .u + l.count .a + l.count .b + l.count .c + l.count .d + l.count .v =
    l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases i <;> simp <;> omega

theorem word_degrees (l : List Slot) :
    (toWord l).count 0 = l.length ∧ (toWord l).count 1 = 5 ∧
    (toWord l).length = l.length + 5 := by
  have h := slot_count l
  simp [toWord,word5,List.count_append,List.count_replicate]
  omega

def pair {n : Nat} {K : Type} (X Y : Mat n K) : Family n K :=
  fun a => if a = 0 then X else Y

section
attribute [local instance] Ring.intCast
variable {r n : Nat} {K : Type} [CommRing K]

def evalTerms (L : List Term) (X Y : Mat n K) : Mat n K :=
  fun i j => total (fun t => (Int.cast t.2 : K) * matrixWord (pair X Y) (toWord t.1) i j) L

def Slots.matrix (f : Slots r) (X Y : Mat n K) := evalTerms f.terms X Y

end

variable {n r : Nat}

theorem Natural.prod {p q : ZM n → ZM n → ZM n} (hp : Natural p) (hq : Natural q) :
    Natural (fun X Y => p X Y ⬝ q X Y) := by
  intro m X Y U V S hx hy
  have a := (Near.refl m (p X Y)).mul (hq m X Y U V S hx hy)
  have b := (hp m X Y U V S hx hy).mul (Near.refl m (q U V))
  rw [← assoc,← assoc] at a
  rw [assoc] at b
  rw [← assoc S] 
  exact a.trans ((Near.of_eq m (assoc _ _ _)).trans b)

theorem natural_word (w : Word) :
    Natural (n:=n) (fun X Y => matrixWord (pair X Y) w) := by
  induction w with
  | nil =>
    intro m X Y U V S _ _
    change Near m (scalar 1 ⬝ S) (S ⬝ scalar 1)
    rw [one_times,times_one]
    exact Near.refl _ _
  | cons a w ih =>
    have q : Natural (n:=n) (fun X Y => pair X Y a) := by
      intro m X Y U V S hx hy
      by_cases e : a = 0 <;> simp [pair,e,hx,hy]
    exact q.prod ih

theorem natural_terms (L : List Term) :
    Natural (n:=n) (evalTerms L) := by
  intro m X Y U V S hx hy i j
  simp only [mmul,evalTerms,← right_factor,← tot_scale]
  rw [tot_swap,tot_swap (List.finRange n)]
  apply ModEq.sum
  rintro ⟨l,z⟩ _
  have h := natural_word (toWord l) m X Y U V S hx hy i j
  have eq : ∀ k, S i k * (z * matrixWord (pair U V) (toWord l) k j) =
      z * (S i k * matrixWord (pair U V) (toWord l) k j) := by intro k; grind
  simp only [Int.cast_id,Int.mul_assoc,eq,tot_scale]
  exact (ModEq.refl m z).mul h

theorem natural_formula (f : Slots r) : Natural (n:=n) f.matrix :=
  natural_terms _

#print axioms natural_formula
end CentralWords
