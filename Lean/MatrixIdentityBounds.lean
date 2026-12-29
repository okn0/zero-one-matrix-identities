import UniversalRecovery
import ScalarIdentities
import CodedIdentity

/-! Both bounds with identical matrix conventions. The integer
identity is first promoted to a coefficient identity over Z.
The coefficients are then mapped to an arbitrary commutative ring.
All sizes are specified by integral inequalities. -/
namespace MatrixWords
open Lean.Grind
attribute [local instance] Ring.intCast
variable {n k q m D : Nat} {K : Type} [CommRing K]
  {L : List Word} {p : Word → Int} {c : Word → K}

theorem integer_formal (pi : ScalarIdentity n L p) (len : Limited D L) :
    FormalIdentity n L p := by
  let S := (List.range (D+1)).map Int.ofNat
  have hd : D < S.length := by simp [S]
  have nd : S.Nodup := nodup_apply List.nodup_range (fun _ _ => Int.ofNat_inj.mp)
  exact pi.formal len.occurrences hd nd

theorem specialize_formal (pi : FormalIdentity n L p) :
    FormalIdentity n L (fun w => (Int.cast (p w) : K)) := by
  intro i j t
  have h := pi i j t
  rw [entry_coeff] at h ⊢
  have h' := congrArg (fun z : Int => (Int.cast z : K)) h
  simpa only [Binary.cast_total,Ring.intCast_zero] using h'

theorem formal_upper (nontrivial : (1:K) ≠ 0) (cap : 2*n ≤ q^m) :
    ∃ (L : List Word) (c : Word → K), L.Nodup ∧ Alphabet q L ∧
      (∀ w ∈ L, w.length=2*n*m) ∧ Nonzero L c ∧ FormalIdentity n L c := by
  obtain ⟨p,pi,w,hw,one⟩ := AL.upper_integer cap
  have same : ∀ v ∈ AL.blocks q (2*n*m), v.length=2*n*m :=
    fun _ hv => (AL.block_mem.mp hv).1
  have len : Limited (2*n*m) (AL.blocks q (2*n*m)) :=
    fun _ hv => Nat.le_of_eq (same _ hv)
  refine ⟨AL.blocks q (2*n*m),fun u => Int.cast (p u),AL.block_unique _ _,
    fun _ hv => (AL.block_mem.mp hv).2,same,⟨w,hw,?_⟩,specialize_formal (integer_formal pi len)⟩
  dsimp only
  rw [one,Ring.intCast_one]
  exact nontrivial

def HasIdentity (P : List Word → (Word → K) → Prop) (q D : Nat) :=
  ∃ L c, L.Nodup ∧ Alphabet q L ∧ Limited D L ∧ Nonzero L c ∧ P L c

theorem HasIdentity.restrict {P Q : List Word → (Word → K) → Prop}
    (h : HasIdentity P q D) (le : ∀ L c, P L c → Q L c) : HasIdentity Q q D := by
  obtain ⟨L,c,nd,ab,len,nz,pi⟩ := h
  exact ⟨L,c,nd,ab,len,nz,le _ _ pi⟩

def MinimumDegree (P : List Word → (Word → K) → Prop) (q d : Nat) :=
  HasIdentity P q d ∧ ∀ e, HasIdentity P q e → d ≤ e

theorem min_degree {P : List Word → (Word → K) → Prop}
    (h : HasIdentity P q D) : ∃ d, MinimumDegree P q d := least_nat _ ⟨D,h⟩

/-- The minimum exists and the bounds hold simultaneously for formal
identities, unrestricted identities and identities on binary tuples. -/
theorem identity_bounds (nontrivial : (1:K) ≠ 0) (hq : 2 ≤ q)
    (order : q^k ≤ n) (cap : 2*n ≤ q^m) :
    ∃ z b g, MinimumDegree (Binary.BinaryIdentity (K:=K) n) q z ∧
      MinimumDegree (ScalarIdentity (K:=K) n) q b ∧
      MinimumDegree (FormalIdentity (K:=K) n) q g ∧
      (k+1)*n < 4096*z ∧ z ≤ b ∧ b ≤ g ∧ g ≤ 2*n*m := by
  obtain ⟨L,c,nd,ab,same,nz,pi⟩ := formal_upper nontrivial cap
  have full : HasIdentity (FormalIdentity (K:=K) n) q (2*n*m) :=
    ⟨L,c,nd,ab,fun _ hw => Nat.le_of_eq (same _ hw),nz,pi⟩
  obtain ⟨g,hg⟩ := min_degree full
  have ordinary : HasIdentity (ScalarIdentity (K:=K) n) q g :=
    hg.1.restrict (fun _ _ h => h.scalar)
  obtain ⟨b,hb⟩ := min_degree ordinary
  have binary : HasIdentity (Binary.BinaryIdentity (K:=K) n) q b :=
    hb.1.restrict (fun _ _ h X _ => h X)
  obtain ⟨z,hz⟩ := min_degree binary
  refine ⟨z,b,g,hz,hb,hg,?_,hz.2 _ binary,hb.2 _ ordinary,hg.2 _ full⟩
  obtain ⟨_,_,unique,alpha,len,nonzero,test⟩ := hz.1
  exact Binary.binary_degree hq order unique alpha len nonzero test

/-- k is the floor of the base-q logarithm of n. m is the ceiling of
the base-q logarithm of 2n. No size assumption beyond positivity. -/
theorem all_orders (nontrivial : (1:K) ≠ 0) (hq : 2 ≤ q) (hn : 1 ≤ n) :
    ∃ k m z b g, q^k ≤ n ∧ n < q^(k+1) ∧ q^(m-1) < 2*n ∧ 2*n ≤ q^m ∧
      MinimumDegree (Binary.BinaryIdentity (K:=K) n) q z ∧
      MinimumDegree (ScalarIdentity (K:=K) n) q b ∧
      MinimumDegree (FormalIdentity (K:=K) n) q g ∧
      (k+1)*n < 4096*z ∧ z ≤ b ∧ b ≤ g ∧ g ≤ 2*n*m := by
  have step (r : Nat) : r < q^r :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hq _)
  obtain ⟨u,gt,first⟩ := least_nat (fun u => n < q^u) ⟨n,step n⟩
  obtain ⟨m,cap,small⟩ := least_nat (fun m => 2*n ≤ q^m) ⟨2*n,Nat.le_of_lt (step _)⟩
  have pu : 0 < u := by cases u with
    | zero => rw [Nat.pow_zero] at gt; omega
    | succ => omega
  have pm : 0 < m := by cases m with
    | zero => rw [Nat.pow_zero] at cap; omega
    | succ => omega
  have order : q^(u-1) ≤ n := by
    apply Nat.le_of_not_lt
    intro bad
    have := first _ bad
    omega
  have lower : q^(m-1) < 2*n := by
    apply Nat.lt_of_not_ge
    intro bad
    have := small _ bad
    omega
  obtain ⟨z,b,g,h⟩ := identity_bounds nontrivial hq order cap
  exact ⟨u-1,m,z,b,g,order,by rwa [Nat.sub_add_cancel pu],lower,cap,h⟩

#print axioms all_orders
#print axioms integer_formal
#print axioms formal_upper
#print axioms Binary.recover_coefficient
#print axioms identity_bounds
end MatrixWords
