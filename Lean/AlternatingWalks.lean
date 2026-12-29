import CloseRow

/-! A path version of the Amitsur--Levitzki theorem over the integers.
Every alternating test summed over length-2n walks from i to j vanishes.
The multiplier removed in the last step is the signed factorial, so
we cancel in the integers before specializing the coefficient ring. -/
namespace MatrixWords.AL

def Positive (l : List Nat) := ∀ a ∈ l, 0 < a

def factor : Nat → Int
  | 0 => 1
  | k+1 => -((k:Int)+1)*factor k

theorem factor_ne (k : Nat) : factor k ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [factor]
    intro zero
    rcases Int.mul_eq_zero.mp zero with e|e <;> omega

variable {n : Nat} {f : Test n} {a b : Nat} {l : List Nat}

theorem uniform_bumps (b : Nat) (k : Int) (F : List Nat → Int) (pos : Positive l)
    (eq : ∀ s, Positive s → s.length=l.length → s.sum=l.sum+b → F s=k) :
    bumps (·+b) l F = (l.length:Int)*k := by
  induction l generalizing F with
  | nil => simp [bumps]
  | cons x l ih =>
    obtain ⟨p,rest⟩ := List.forall_mem_cons.mp pos
    have first : F ((x+b)::l) = k :=
      eq _ (List.forall_mem_cons.mpr ⟨by omega,rest⟩) rfl (by simp; omega)
    have next := ih (fun s => F (x::s)) rest (by
      intro s ok len sum
      exact eq _ (List.forall_mem_cons.mpr ⟨p,ok⟩) (by simp [len]) (by simp [sum]; omega))
    rw [bumps,first,next]
    rw [List.length_cons,show ((l.length+1:Nat):Int)=(l.length:Int)+1 by omega,
      Int.add_mul,Int.one_mul]
    omega

def contracted (i j : Fin n) (a : Nat) (l : List Nat) (f : Test n) (w : Steps n) :=
  close i j a l (fun C r => minor C r f w)

theorem contract_step (h : Skew f) (pos : 0 < b) (i j : Fin n)
    (a : Nat) (l : List Nat) (w : Steps n) :
    contracted i j a (b::l) f w = -(contracted i j (a+b) l f w +
      bumps (·+b) l (fun s => contracted i j a s f w)) := by
  unfold contracted
  rw [close,close_total]
  simp only [close_row h pos]
  rw [close_neg,close_bumps]

theorem contract_formula (h : Skew f) (i j : Fin n) (a : Nat) (l : List Nat)
    (pos : Positive l) (w : Steps n) :
    contracted i j a l f w =
      factor l.length * paths (2*(a+l.sum)) i j f w := by
  suffices H : ∀ k l a, l.length=k → Positive l →
      contracted i j a l f w = factor k * paths (2*(a+l.sum)) i j f w by
    exact H _ l a rfl pos
  intro k
  induction k with
  | zero =>
    intro l a len _
    have := List.eq_nil_of_length_eq_zero len
    subst l
    simp [contracted,close,minor,pick,factor]
  | succ k ih =>
    intro l a len pl
    cases l with
    | nil => contradiction
    | cons b l =>
      obtain ⟨p,rest⟩ := List.forall_mem_cons.mp pl
      have eq : l.length=k := Nat.succ.inj len
      let m := factor k * paths (2*(a+b+l.sum)) i j f w
      have step : bumps (·+b) l (fun s => contracted i j a s f w) = (l.length:Int)*m := by
        apply uniform_bumps b m _ rest
        intro s valid e sm
        rw [ih _ _ (e.trans eq) valid,show a+s.sum=a+b+l.sum by omega]
      rw [contract_step h p,step,ih l _ eq rest,List.sum_cons,eq,factor,
        show a+(b+l.sum)=a+b+l.sum by omega]
      unfold m
      grind

theorem alternating_walks (h : Skew f) (i j : Fin n) (w : Steps n) :
    paths (2*n) i j f w = 0 := by
  let l := List.replicate n 1
  have pos : Positive l := fun _ ha => by have := (List.mem_replicate.mp ha).2; omega
  have zero : contracted i j 0 l f w = 0 := by
    unfold contracted
    rw [← close_zero i j 0 l]
    apply close_agree
    intro C r len
    exact tall_minor h _ _ _ (by simp [l] at len; omega)
  rw [contract_formula h i j 0 l pos w] at zero
  simp only [l,List.sum_replicate_nat,Nat.mul_one,Nat.zero_add] at zero
  exact (Int.mul_eq_zero.mp zero).resolve_left (factor_ne _)

#print axioms contract_formula
#print axioms alternating_walks
end MatrixWords.AL
