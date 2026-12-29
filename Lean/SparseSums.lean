import Std

/-!
Finite sums over lists and sparse polynomials. A term in the latter is
a list of variables with a coefficient. Neither the variables in a term
nor the list of terms is assumed free of repetitions. Coefficients collect
all terms modulo permutation of their variables.
-/
namespace MatrixWords
open Lean.Grind
variable {A B K : Type} [CommSemiring K]

def total (f : A → K) : List A → K
  | [] => 0
  | a::l => f a + total f l

@[simp] theorem total_nil (f : A → K) : total f [] = 0 := rfl
@[simp] theorem total_cons (f : A → K) (a : A) (l : List A) :
    total f (a::l) = f a + total f l := rfl

theorem tot_congr {f g : A → K} {l : List A}
    (h : ∀ a ∈ l, f a = g a) : total f l = total g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [total_cons,total_cons,h _ List.mem_cons_self,
      ih (fun _ ha => h _ (List.mem_cons_of_mem _ ha))]

theorem tot_perm {l m : List A} (f : A → K) (h : l.Perm m) :
    total f l = total f m := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [total_cons,total_cons,ih]
  | swap a b l => simp only [total_cons]; grind
  | trans _ _ ih ih' => exact ih.trans ih'

theorem tot_zero {f : A → K} {l : List A}
    (h : ∀ a ∈ l, f a = 0) : total f l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [total_cons,h _ List.mem_cons_self,ih (fun _ ha => h _ (List.mem_cons_of_mem _ ha)),
      Semiring.add_zero]

theorem tot_single {l : List A} {a : A} (f : A → K) (h : l.Nodup) (ha : a ∈ l)
    (zero : ∀ b ∈ l, b ≠ a → f b = 0) : total f l = f a := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [total_cons]
    obtain ⟨nb,h'⟩ := List.nodup_cons.mp h
    by_cases eq : b = a
    · subst b
      rw [tot_zero (l:=l) (f:=f) (fun x hx => zero x (List.mem_cons_of_mem _ hx)
        (fun he => nb (he ▸ hx))),Semiring.add_zero]
    · have hmem := (List.mem_cons.mp ha).resolve_left (Ne.symm eq)
      rw [zero b List.mem_cons_self eq,
        ih h' hmem (fun _ hx => zero _ (List.mem_cons_of_mem _ hx)),
        Semiring.add_comm,Semiring.add_zero]

theorem tot_map (f : A → B) (g : B → K) (l : List A) :
    total g (l.map f) = total (fun a => g (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,total_cons,total_cons,ih]

theorem tot_append (f : A → K) (l m : List A) :
    total f (l++m) = total f l + total f m := by
  induction l with
  | nil => simp only [List.nil_append,total_nil]; grind
  | cons a l ih =>
    rw [List.cons_append,total_cons,ih,total_cons,Semiring.add_assoc]

theorem tot_join (f : A → List B) (g : B → K) (l : List A) :
    total g (l.flatMap f) = total (fun a => total g (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,tot_append,ih,total_cons]

theorem tot_filter (l : List A) (p : A → Bool) (f : A → K) :
    total f (l.filter p) = total (fun a => if p a then f a else 0) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons,total_cons]
    split
    · rw [total_cons,ih]
    · rw [ih,Semiring.add_comm,Semiring.add_zero]

theorem tot_add (f g : A → K) (l : List A) :
    total (fun a => f a + g a) l = total f l + total g l := by
  induction l with
  | nil => exact (Semiring.add_zero (0 : K)).symm
  | cons a l ih => simp only [total_cons,ih]; grind

theorem tot_scale (c : K) (f : A → K) (l : List A) :
    total (fun a => c * f a) l = c * total f l := by
  induction l with
  | nil => exact (Semiring.mul_zero c).symm
  | cons a l ih => simp only [total_cons,ih,Semiring.left_distrib]

theorem tot_swap (l : List A) (m : List B) (f : A → B → K) :
    total (fun a => total (f a) m) l =
    total (fun b => total (fun a => f a b) l) m := by
  induction l with
  | nil => exact (tot_zero (fun _ _ => rfl)).symm
  | cons a l ih =>
    simp only [total_cons,ih]
    exact (tot_add _ _ _).symm

abbrev Sparse (A K : Type) := List (List A × K)

def coeff [DecidableEq A] (t : List A) (P : Sparse A K) : K :=
  total (fun s => if s.1.Perm t then s.2 else 0) P

theorem coeff_perm [DecidableEq A] {s t : List A} (h : s.Perm t) (P : Sparse A K) :
    coeff s P = coeff t P := by
  apply tot_congr
  intro u _
  have eq : u.1.Perm s ↔ u.1.Perm t :=
    ⟨fun p => p.trans h,fun p => p.trans h.symm⟩
  simp only [eq]

def mon (x : A → K) : List A → K
  | [] => 1
  | a::l => x a * mon x l

theorem mon_perm (x : A → K) {l m : List A} (h : l.Perm m) :
    mon x l = mon x m := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [mon,mon,ih]
  | swap a b l => simp only [mon]; grind
  | trans _ _ ih ih' => exact ih.trans ih'

def value (x : A → K) (P : Sparse A K) :=
  total (fun s => s.2 * mon x s.1) P

def DegreeAtMost (D : Nat) (P : Sparse A K) : Prop :=
  ∀ s ∈ P, s.1.length ≤ D

#print axioms tot_single
#print axioms coeff_perm
#print axioms mon_perm
end MatrixWords
