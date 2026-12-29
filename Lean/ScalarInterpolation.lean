import SparseSums

/-!
Elementary interpolation with cancellation for nonzero scalars. Everything is expressed with
finite lists, so the test set may lie in a finite field as well.
-/
namespace MatrixWords
open Lean.Grind
class RootCancel (K : Type) [CommRing K] : Prop where
  cancel : ∀ x a y : K, x ≠ a → (x-a)*y=0 → y=0

instance {K : Type} [Field K] : RootCancel K where
  cancel := by intro x a y ne zero; grind

instance : RootCancel Int where
  cancel := by
    intro x a y ne z
    rcases Int.mul_eq_zero.mp z with he|he <;> omega

variable {K A : Type} [CommRing K] {d : Nat} {S : List K}

def horner : Nat → (Nat → K) → K → K
  | 0, f, _ => f 0
  | m+1, f, x => f 0 + x * horner m (fun j => f (j+1)) x

theorem horner_zero (d : Nat) (x : K) {f : Nat → K} (h : ∀ j ≤ d, f j = 0) :
    horner d f x = 0 := by
  induction d generalizing f with
  | zero => exact h 0 (Nat.le_refl _)
  | succ d ih =>
    rw [horner,h 0 (by omega),ih (fun j hj => h (j+1) (by omega)),Semiring.mul_zero,
      Semiring.add_zero]

/-- Synthetic division by x-a. We keep track of exactly what we need for
recovery of the original coefficients. -/
theorem horner_divide (d : Nat) (f : Nat → K) (a : K) :
    ∃ g : Nat → K,
      (∀ x, horner (d+1) f x = horner (d+1) f a + (x-a)*horner d g x) ∧
      ((∀ j ≤ d, g j = 0) → ∀ i ≤ d, f (i+1) = 0) := by
  induction d generalizing f with
  | zero =>
    refine ⟨fun _ => f 1,?_,?_⟩
    · intro x; simp only [horner]; grind
    · intro h i hi
      rw [show i = 0 by omega]
      exact h 0 (Nat.le_refl _)
  | succ d ih =>
    let tail := fun j => f (j+1)
    obtain ⟨g,diff,undo⟩ := ih tail
    let G := fun j => match j with
      | 0 => horner (d+1) tail a
      | k+1 => g k
    refine ⟨G,?_,?_⟩
    · intro x
      change f 0 + x*horner (d+1) tail x =
        f 0 + a*horner (d+1) tail a + (x-a)*(horner (d+1) tail a+x*horner d g x)
      rw [diff x]
      grind
    · intro h
      have lower := undo (fun j hj => h (j+1) (by omega))
      intro i hi
      cases i with
      | zero =>
        have h0 : horner (d+1) tail a = 0 := h 0 (by omega)
        rw [horner,horner_zero d a lower,Semiring.mul_zero,Semiring.add_zero] at h0
        exact h0
      | succ i => exact lower i (by omega)

theorem interpolation [RootCancel K] (f : Nat → K) (hd : d < S.length)
    (distinct : S.Nodup) (vanish : ∀ x ∈ S, horner d f x = 0) : ∀ j ≤ d, f j = 0 := by
  induction d generalizing f S with
  | zero =>
    cases S with
    | nil => contradiction
    | cons a S =>
      intro j hj
      rw [show j=0 by omega]
      exact vanish a List.mem_cons_self
  | succ d ih =>
    cases S with
    | nil => simp at hd
    | cons a S =>
      obtain ⟨no,nd⟩ := List.nodup_cons.mp distinct
      obtain ⟨g,diff,undo⟩ := horner_divide d f a
      have root := vanish a List.mem_cons_self
      have tails : ∀ i ≤ d, f (i+1) = 0 := by
        apply undo
        apply ih g (S:=S) (by simpa using hd) nd
        intro x hx
        have ne : x ≠ a := fun h => no (h ▸ hx)
        have eq := diff x
        rw [vanish x (List.mem_cons_of_mem a hx),root] at eq
        exact RootCancel.cancel x a _ ne (by rw [Semiring.add_comm,Semiring.add_zero] at eq; exact eq.symm)
      intro j hj
      cases j with
      | zero =>
        rw [horner,horner_zero d a tails,Semiring.mul_zero,Semiring.add_zero] at root
        exact root
      | succ j => exact tails j (by omega)

theorem horner_sum (l : List A) (f : A → Nat → K) (d : Nat) (x : K) :
    horner d (fun j => total (fun a => f a j) l) x =
      total (fun a => horner d (f a) x) l := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [horner]
    change total (fun a => f a 0) l +
      x * horner d (fun j => total (fun a => f a (j+1)) l) x = _
    rw [ih (fun a j => f a (j+1)),← tot_scale,← tot_add]
    rfl

theorem horner_term (x y : K) {r d : Nat} (bound : r ≤ d) :
    horner d (fun j => if r=j then y else 0) x = x^r * y := by
  induction d generalizing r with
  | zero =>
    rw [show r = 0 by omega]
    simp [horner,Semiring.pow_zero,Semiring.one_mul]
  | succ d ih =>
    rw [horner]
    cases r with
    | zero =>
      rw [horner_zero d x (fun j _ => by simp)]
      simp [Semiring.mul_zero,Semiring.add_zero,Semiring.pow_zero,
        Semiring.one_mul]
    | succ r =>
      simp only [Nat.succ_ne_zero,if_false,Nat.succ.injEq]
      rw [ih (by omega),Semiring.pow_succ]
      grind

/-- Collecting one power in a sparse expansion. -/
theorem recover_power [RootCancel K] (l : List A) (e : A → Nat) (b : A → K)
    (hd : d < S.length) (distinct : S.Nodup) (bound : ∀ a ∈ l, e a ≤ d)
    (vanish : ∀ x ∈ S, total (fun a => x^(e a) * b a) l = 0)
    (j : Nat) : total (fun a => if e a = j then b a else 0) l = 0 := by
  by_cases hj : j ≤ d
  · let f := fun (a : A) (r : Nat) => if e a = r then b a else 0
    apply interpolation (fun r => total (fun a => f a r) l) hd distinct _ j hj
    intro x hx
    rw [horner_sum]
    exact (tot_congr (fun a ha => horner_term x (b a) (bound a ha))).trans (vanish _ hx)
  · apply tot_zero
    intro a ha
    exact if_neg (by have := bound a ha; omega)

def InfiniteScalars (K : Type) : Prop := ∀ l : List K, ∃ a, a ∉ l

omit [CommRing K] in
theorem large_sample (inf : InfiniteScalars K) (d : Nat) :
    ∃ S : List K, S.Nodup ∧ d < S.length := by
  induction d with
  | zero =>
    obtain ⟨a,_⟩ := inf []
    exact ⟨[a],by simp,by simp⟩
  | succ d ih =>
    obtain ⟨S,nd,hd⟩ := ih
    obtain ⟨a,ha⟩ := inf S
    exact ⟨a::S,List.nodup_cons.mpr ⟨ha,nd⟩,by simpa using hd⟩

#print axioms interpolation
#print axioms recover_power
end MatrixWords
