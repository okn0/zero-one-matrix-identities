import GenericCoefficients
import GridCoefficients

/-!
From formal identities to evaluations over the ground field and back.
The implication from a scalar identity uses an explicit cardinality
hypothesis on the field. That hypothesis cannot simply be dropped.
-/
namespace MatrixWords
open Lean.Grind
variable {n q k D r : Nat} {A K : Type}
  {L : List Word} {c : Word → K} {S : List K}

section
variable [CommSemiring K]

theorem tot_partition (p : A → Bool) (g : A → K) (l : List A) :
    total g l = total g (l.filter p) + total g (l.filter (fun a => !(p a))) := by
  rw [tot_filter,tot_filter,← tot_add]
  apply tot_congr
  intro a _
  cases hp : p a <;> simp <;> grind

theorem vanish_formal [DecidableEq A] (x : A → K) (P : Sparse A K)
    (h : ∀ t, coeff t P = 0) : value x P = 0 := by
  cases hp : P with
  | nil => rfl
  | cons s l =>
    rw [hp] at h
    let p := fun u : List A × K => decide (u.1.Perm s.1)
    let rem := (s::l).filter (fun u => !(p u))
    have shorter : rem.length < (s::l).length := by
      have eq : rem = l.filter (fun u => !(p u)) :=
        List.filter_cons_of_neg (by simp [p])
      rw [eq,List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    have all_zero (t) : coeff t rem = 0 := by
      rw [coeff]
      unfold rem
      rw [tot_filter]
      by_cases ht : t.Perm s.1
      · apply tot_zero
        intro a _
        by_cases h' : a.1.Perm t
        · simp [p,h'.trans ht]
        · simp [h']
      · refine Eq.trans ?_ (h t)
        apply tot_congr
        intro a _
        by_cases h' : a.1.Perm t
        · have no : ¬a.1.Perm s.1 := fun he => ht (h'.symm.trans he)
          simp [p,no]
        · simp [h']
    have vanish := vanish_formal x rem all_zero
    have first : value x ((s::l).filter p) = mon x s.1 * coeff s.1 (s::l) := by
      rw [value,tot_filter,coeff,← tot_scale]
      apply tot_congr
      intro a _
      by_cases test : a.1.Perm s.1
      · simp [p,test,mon_perm x test,CommSemiring.mul_comm]
      · simp [p,test,Semiring.mul_zero]
    rw [h,Semiring.mul_zero] at first
    exact (tot_partition p (fun s => s.2 * mon x s.1) (s::l)).trans
      (by change value x ((s::l).filter p) + value x rem = 0
          rw [first,vanish,Semiring.add_zero])
termination_by P.length
decreasing_by rw [hp]; exact shorter

theorem FormalIdentity.scalar (h : FormalIdentity n L c) : ScalarIdentity n L c := by
  intro X i j
  let x : Edge (Fin n) → K := fun e => X e.sym e.src e.dst
  exact (entry_value L c i j x).symm.trans (vanish_formal x _ (h i j))

end

def Occurrences (r : Nat) (L : List Word) : Prop :=
  ∀ v ∈ L, ∀ a, v.count a ≤ r

theorem Limited.occurrences (h : Limited D L) : Occurrences D L :=
  fun v hv _ => Nat.le_trans List.count_le_length (h v hv)

theorem entry_occurrences (h : Occurrences r L) (c : Word → K) (i j : Fin n) :
    AtMostEach r (entry L c i j) := by
  intro s hs e
  obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp hs
  obtain ⟨es,he,rfl⟩ := List.mem_map.mp hm
  have le := h v hv e.sym
  rw [← (mem_expand.mp he).2] at le
  exact Nat.le_trans (List.count_le_count_map (f:=Edge.sym)) le

theorem ScalarIdentity.formal [CommRing K] [RootCancel K]
    (h : ScalarIdentity n L c) (occ : Occurrences r L)
    (hd : r < S.length) (nd : S.Nodup) : FormalIdentity n L c := by
  intro i j t
  apply scalar_coeff hd nd (entry_occurrences occ c i j) _ t
  intro x
  exact (entry_value _ _ _ _ x).trans (h _ i j)

section
variable [Field K]

theorem identity_equivalence (inf : InfiniteScalars K) (len : Limited D L) :
    ScalarIdentity n L c ↔ FormalIdentity n L c := by
  obtain ⟨S,nd,size⟩ := large_sample inf D
  exact ⟨fun h => h.formal len.occurrences size nd, FormalIdentity.scalar⟩

/-- Fully numerical matrix witness, with *all* entries chosen from S. -/
theorem grid_witness (hq : 2 ≤ q) (order : q^k ≤ n) (size : 4608*D ≤ (k+1)*n)
    (unique : L.Nodup) (alphabet : Alphabet q L) (len : Limited D L)
    (hn : Nonzero L c) (occ : Occurrences r L)
    (hd : r < S.length) (nd : S.Nodup) (origin : (0:K) ∈ S) :
    ∃ (X : Family n K) (i j : Fin n), (∀ a u v, X a u v ∈ S) ∧ evaluate L c X i j ≠ 0 := by
  obtain ⟨i,j,t,w,_,nz,eq⟩ :=
    coefficient_witness hq order size unique alphabet len hn
  apply Classical.byContradiction
  intro no
  apply nz
  rw [← eq]
  apply grid_coeff hd nd origin (entry_occurrences occ c i j) _ t
  intro x hx
  rw [entry_value]
  exact Classical.byContradiction (fun ne => no
    ⟨asFamily x,i,j,fun a u v => hx ⟨u,a,v⟩,ne⟩)

/-- Any field, with an explicit condition on the individual degrees. -/
theorem scalar_degree (hq : 2 ≤ q) (order : q^k ≤ n)
    (unique : L.Nodup) (alphabet : Alphabet q L) (len : Limited D L)
    (hn : Nonzero L c) (pi : ScalarIdentity n L c)
    (occ : Occurrences r L) (hd : r < S.length) (nd : S.Nodup) :
    (k+1)*n < 4608*D :=
  formal_degree hq order unique alphabet len hn (pi.formal occ hd nd)

/-- Infinite fields, in particular the characteristic-zero question for
two variables. k can be any natural number with q^k at most n. -/
theorem infinite_degree (inf : InfiniteScalars K) (hq : 2 ≤ q) (order : q^k ≤ n)
    (unique : L.Nodup) (alphabet : Alphabet q L) (len : Limited D L)
    (hn : Nonzero L c) (pi : ScalarIdentity n L c) :
    (k+1)*n < 4608*D :=
  formal_degree hq order unique alphabet len hn ((identity_equivalence inf len).mp pi)

#print axioms identity_equivalence
#print axioms grid_witness
#print axioms scalar_degree
#print axioms infinite_degree
end
end MatrixWords
