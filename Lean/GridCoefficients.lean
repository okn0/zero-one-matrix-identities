import ScalarInterpolation

/-!
A grid of more than d scalars suffices if the exponent of each
indeterminate in every term is at most d. No bound on the number of
indeterminates is needed. The proof peels off all copies of one selected
variable at a time.
-/
namespace MatrixWords
open Lean.Grind
variable {A K : Type} [DecidableEq A] [CommRing K] {d : Nat}
  {P : Sparse A K} {S : List K}

def discard (a : A) (l : List A) := l.filter (fun b => decide (b ≠ a))

theorem discard_split (a : A) (l : List A) :
    l.Perm (List.replicate (l.count a) a ++ discard a l) := by
  induction l with
  | nil => simp [discard]
  | cons b l ih =>
    by_cases h : b = a
    · subst b
      simp only [List.count_cons_self,List.replicate_succ,List.cons_append]
      have eq : discard a (a::l) = discard a l := by simp [discard]
      rw [eq]
      exact .cons _ ih
    · rw [List.count_cons_of_ne h]
      have eq : discard a (b::l) = b::discard a l := by simp [discard,h]
      rw [eq]
      exact (List.Perm.cons _ ih).trans List.perm_middle.symm

theorem discard_perm (a : A) (l m : List A) :
    l.Perm m ↔ l.count a = m.count a ∧ (discard a l).Perm (discard a m) := by
  constructor
  · intro h
    exact ⟨h.count_eq a,h.filter _⟩
  · rintro ⟨same,rest⟩
    have lhs := discard_split a l
    rw [same] at lhs
    exact lhs.trans ((rest.append_left _).trans (discard_split a m).symm)

def extract (a : A) (r : Nat) (P : Sparse A K) : Sparse A K :=
  P.map fun s => (discard a s.1,if s.1.count a = r then s.2 else 0)

theorem extract_coeff (a : A) (t : List A) (P : Sparse A K) :
    coeff (discard a t) (extract a (t.count a) P) = coeff t P := by
  rw [coeff,extract,tot_map,coeff]
  apply tot_congr
  intro s _
  simp only [discard_perm a s.1 t]
  split <;> split <;> simp_all

def AtMostEach (d : Nat) (P : Sparse A K) : Prop := ∀ s ∈ P, ∀ a, s.1.count a ≤ d

omit [CommRing K] in
theorem DegreeAtMost.each (h : DegreeAtMost d P) : AtMostEach d P :=
  fun s hs _ => Nat.le_trans List.count_le_length (h s hs)

theorem AtMostEach.extract_bound (a : A) (r : Nat) (h : AtMostEach d P) :
    AtMostEach d (extract a r P) := by
  intro s hs b
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  have le := h t ht b
  change (discard a t.1).count b ≤ d
  have eq := (discard_split a t.1).count_eq b
  rw [List.count_append] at eq
  omega

def OnGrid (S : List K) (P : Sparse A K) : Prop :=
  ∀ x : A → K, (∀ a, x a ∈ S) → value x P = 0

def assign (x : A → K) (a : A) (z : K) (b : A) := if b = a then z else x b

theorem mon_assign (x : A → K) (a : A) (z : K) (l : List A) :
    mon (assign x a z) l = z^(l.count a) * mon x (discard a l) := by
  induction l with
  | nil => simp [mon,discard,Semiring.pow_zero,Semiring.one_mul]
  | cons b l ih =>
    rw [mon,ih]
    by_cases eq : b = a
    · subst b
      rw [List.count_cons_self,Semiring.pow_succ]
      have same : discard a (a::l) = discard a l := by simp [discard]
      rw [same]
      simp only [assign]
      grind
    · rw [List.count_cons_of_ne eq]
      have same : discard a (b::l) = b::discard a l := by simp [discard,eq]
      rw [same,mon]
      simp only [assign,if_neg eq]
      grind

theorem OnGrid.reduce [RootCancel K] (grid : OnGrid S P) (h : AtMostEach d P)
    (hd : d < S.length) (nd : S.Nodup) (a : A) (r : Nat) :
    OnGrid S (extract a r P) := by
  intro x hx
  let e := fun s : List A × K => s.1.count a
  let b := fun s : List A × K => s.2 * mon x (discard a s.1)
  have roots (y : K) (hy : y ∈ S) : total (fun s => y^(e s) * b s) P = 0 := by
    have z := grid (assign x a y) (fun u => by unfold assign; split; exact hy; exact hx _)
    rw [← z,value]
    apply tot_congr
    intro s _
    rw [mon_assign]
    unfold b e
    grind
  have eq := recover_power P e b hd nd (fun s hs => h s hs a) roots r
  rw [value,extract,tot_map]
  refine Eq.trans ?_ eq
  apply tot_congr
  intro s _
  unfold e b
  dsimp only
  by_cases eq : s.1.count a = r <;> simp [eq,Semiring.zero_mul]

theorem const_term (P : Sparse A K) :
    coeff [] P = value (fun _ => 0) P := by
  apply tot_congr
  rintro ⟨l,c⟩ _
  cases l with
  | nil => simp [mon,Semiring.mul_one]
  | cons a l =>
    have no : ¬(a::l).Perm [] := fun h => by have := h.eq_nil; contradiction
    simp [no,mon,Semiring.zero_mul,Semiring.mul_zero]

theorem grid_coeff [RootCancel K] (hd : d < S.length) (nd : S.Nodup) (origin : (0:K) ∈ S)
    {P : Sparse A K} (h : AtMostEach d P) (grid : OnGrid S P) (t : List A) : coeff t P = 0 := by
  cases t with
    | nil => exact (const_term P).trans (grid _ (fun _ => origin))
    | cons a t =>
      have len : (discard a (a::t)).length < (a::t).length := by
        have eq := (discard_split a (a::t)).length_eq
        rw [List.length_append,List.length_replicate,List.count_cons_self] at eq
        omega
      rw [← extract_coeff a]
      exact grid_coeff hd nd origin (h.extract_bound _ _) (grid.reduce h hd nd _ _) _
termination_by t.length
decreasing_by exact len

theorem scalar_coeff [RootCancel K] (hd : d < S.length) (nd : S.Nodup)
    (h : AtMostEach d P) (vanish : ∀ x : A → K, value x P = 0)
    (t : List A) : coeff t P = 0 := by
  by_cases zero : (0 : K) ∈ S
  · exact grid_coeff hd nd zero h (fun x _ => vanish x) t
  · exact grid_coeff (S:=0::S) (by simp; omega : d < _)
      (List.nodup_cons.mpr ⟨zero,nd⟩) List.mem_cons_self h (fun x _ => vanish x) t

#print axioms extract_coeff
#print axioms grid_coeff
#print axioms scalar_coeff
end MatrixWords
