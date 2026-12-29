import TwinRanks

/-!
Gates and shared interiors. A private step spells its initial letter and
the extra string stored in its target gate. A shared step spells just
one letter. Allowed paths need not be edge-simple.
-/
namespace MatrixWords.Binary

inductive Gate (A : Type)
  | own (serial : Nat) (rest : Word)
  | link (name : A) (clock : Nat) (tag : Word)
deriving DecidableEq, Repr

inductive Point (A : Type)
  | door (g : Gate A)
  | inside (name : A) (level index : Nat)
deriving DecidableEq, Repr

abbrev Layout (A : Type) := A → Ranking
abbrev Arrows (A : Type) := List (Edge (Point A))
open Point
variable {A : Type} {C : Layout A} {n : A}
  {a b c d i j t r z q : Nat} {η θ u v : Word} {es : Arrows A}

def text (e : Edge (Point A)) : Word :=
  match e.dst with
  | .door (.own _ rest) => e.sym :: rest
  | _ => [e.sym]

def spell (es : Arrows A) : Word := es.flatMap text

@[simp] theorem spell_append (es fs : Arrows A) :
    spell (es++fs) = spell es ++ spell fs := List.flatMap_append

def node (C : Layout A) (n : A) (b : Nat) (η u : Word) : Point A :=
  match u with
  | [] => door (.link n b η)
  | a::v => inside n (v.length+1) (b+(C n).place (a::v) η)

def step (C : Layout A) (n : A) (b : Nat) (η : Word) (a : Nat) (u : Word) :
    Edge (Point A) :=
  ⟨node C n b η (a::u),a,node C n b η u⟩

def route (C : Layout A) (n : A) (b : Nat) (η : Word) : Word → Arrows A
  | [] => []
  | a::u => step C n b η a u :: route C n b η u

@[simp] theorem step_text (C : Layout A) (n : A) (b : Nat) (η : Word)
    (a : Nat) (u : Word) : text (step C n b η a u) = [a] := by
  cases u <;> rfl

@[simp] theorem step_spell (C : Layout A) (n : A) (b : Nat) (η : Word)
    (a : Nat) (u : Word) (es : Arrows A) :
    spell (step C n b η a u :: es) = a :: spell es := by
  simp [spell]

@[simp] theorem route_text (C : Layout A) (n : A) (b : Nat) (η u : Word) :
    spell (route C n b η u) = u := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [route,step_spell,ih]

theorem route_ok (C : Layout A) (n : A) (b : Nat) (η u : Word) :
    Walk (node C n b η u) (route C n b η u) (door (.link n b η)) := by
  induction u with
  | nil => exact .nil _
  | cons a u ih => exact .cons rfl ih

/-- A shared path is free to switch between occurrences at each level.
The lower bound on the clock is encoded by 'z ≤ c+r'. -/
inductive Hop (C : Layout A) (n : A) (z r : Nat) :
    Nat → Nat → Arrows A → Nat → Word → Prop
  | last {c a : Nat} {θ : Word} (low : z ≤ c+r) (ok : (C n).Valid [a] θ) :
    Hop C n z r 1 (c+(C n).place [a] θ) [step C n c θ a []] c θ
  | more {c a d : Nat} {v θ : Word} {b : Nat} {η : Word} {es : Arrows A} (low : z ≤ c+r) (ok : (C n).Valid (a::d::v) θ)
      (rest : Hop C n z r (v.length+1) (c+(C n).place (d::v) θ) es b η) :
    Hop C n z r (v.length+2) (c+(C n).place (a::d::v) θ)
      (step C n c θ a (d::v)::es) b η

theorem Hop.size (h : Hop C n z r t j es c θ) : (spell es).length = t := by
  induction h with
  | last => rfl
  | more _ _ _ ih => rw [step_spell,List.length_cons,ih]

theorem Hop.path (h : Hop C n z r t j es c θ) :
    Walk (inside n t j) es (door (.link n c θ)) := by
  induction h with
  | last => exact .cons rfl (.nil _)
  | more _ _ _ ih => exact .cons rfl ih

theorem Hop.strong (h : Hop C n z 0 t j es c θ) (ref : (C n).Valid u η)
    (len : u.length = t) (start : j ≤ z+(C n).place u η) :
    spell es < u ∨
    (es = route C n z η u ∧ c = z ∧ θ = η ∧ j = z+(C n).place u η) ∨
    (spell es = u ∧ θ < η ∧ z ≤ c ∧ c ≤ z+(C n).penalty) := by
  induction h generalizing u with
  | @last c a θ low ok =>
    obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp len
    have le : (C n).place [a] θ ≤ (C n).place [d] η := by omega
    have cmp : a::θ ≤ d::η := Ranking.read ok ref rfl le
    rcases List.cons_le_cons_iff.mp cmp with lt | ⟨rfl,tail⟩
    · exact Or.inl (List.cons_lt_cons_iff.mpr (Or.inl lt))
    rcases List.le_iff_lt_or_eq.mp tail with lt|rfl
    · have sm := Ranking.small (C n) (u:=[a]) η θ (by simp)
      exact Or.inr (Or.inr ⟨rfl,lt,by omega,by omega⟩)
    · have eq : c = z := by omega
      subst c
      exact Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)
  | @more y a e v φ c θ es low ok _ ih =>
    cases u with
    | nil => simp at len
    | cons d u =>
      have same : (e::v).length = u.length := by simp at len ⊢; omega
      have le : (C n).place (a::e::v) φ ≤ (C n).place (d::u) η := by omega
      have cmp : a::((e::v)++φ) ≤ d::(u++η) :=
        Ranking.read ok ref (by simp only [List.length_cons] at len ⊢; omega) le
      rw [step_spell]
      rcases List.cons_le_cons_iff.mp cmp with lt|⟨rfl,_⟩
      · exact Or.inl (List.cons_lt_cons_iff.mpr (Or.inl lt))
      obtain ⟨mono,force⟩ := Ranking.gap ok ref same le
      rcases ih ref.tail same.symm (by omega) with lt | ⟨eqs,c0,tag0,eq⟩ | ⟨word,lt,lo,hi⟩
      · exact Or.inl (List.cons_lt_cons_self.mpr lt)
      · subst c θ es
        obtain ⟨rfl,rfl⟩ := force (by omega)
        have eq : y = z := by omega
        subst y
        exact Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)
      · exact Or.inr (Or.inr ⟨congrArg (List.cons _) word,lt,lo,hi⟩)

theorem allowance {D : Ranking} (ok : D.Valid v θ) (ref : D.Valid u η)
    (same : v.length = u.length) (low : z ≤ c+D.R)
    (used : i ≤ D.J)
    (start : c+D.place v θ ≤ z+D.place u η + i*D.penalty) : v ≤ u := by
  apply List.not_lt.mp
  intro lt
  have gap := Ranking.large ref ok same.symm lt
  have paid := Nat.mul_le_mul_right D.penalty used
  unfold Ranking.scale at gap
  omega

theorem allowance_next {D : Ranking} (ok : D.Valid (a::v) θ) (ref : D.Valid (a::u) η)
    (same : v.length = u.length) (pos : 0 < v.length)
    (le : v ≤ u)
    (start : c+D.place (a::v) θ ≤ z+D.place (a::u) η + i*D.penalty) :
    c+D.place v θ ≤ z+D.place u η + (i+1)*D.penalty := by
  rw [Nat.succ_mul]
  by_cases ahead : D.place (a::v) θ ≤ D.place (a::u) η
  · have := (Ranking.gap ok ref same ahead).1
    omega
  · rcases List.le_iff_lt_or_eq.mp le with lt|rfl
    · have lt' : (a::v) < (a::u) := List.cons_lt_cons_self.mpr lt
      have := Ranking.large ok ref (by simp [same]) lt'
      omega
    · have := Ranking.small D (u:=v) θ η pos
      omega

theorem Hop.weak (h : Hop C n z (C n).R t j es c θ) (ref : (C n).Valid u η)
    (len : u.length = t) (consumed : i+t ≤ (C n).J)
    (start : j ≤ z+(C n).place u η + i*(C n).penalty) :
    spell es ≤ u := by
  induction h generalizing u i with
  | @last c a θ low ok =>
    obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp len
    exact allowance ok ref rfl low (by omega) start
  | @more y a e v φ c θ es low ok _ ih =>
    cases u with
    | nil => simp at len
    | cons d u =>
      have same : (e::v).length = u.length := by simp at len ⊢; omega
      have le := allowance ok ref (by simp at len ⊢; omega) low (by omega) start
      rw [step_spell,List.cons_le_cons_iff]
      rcases List.cons_le_cons_iff.mp le with lt|⟨rfl,tail⟩
      · exact Or.inl lt
      have next := allowance_next ok ref same (by simp) tail start
      exact Or.inr ⟨rfl,ih ref.tail same.symm (by omega : i+1+_ ≤ _) next⟩

#print axioms Hop.strong
#print axioms Hop.weak
end MatrixWords.Binary
