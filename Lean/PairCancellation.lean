import TwoOpenRows

/-! Two open paths share all the contracted rows in either order.
The two weighted sums count how many rows can be attached first.
At total k every split occurs exactly k times. -/
namespace MatrixWords.AL

def lineSum (F : Nat → Nat → Int) : Nat → Nat → Nat → Int
  | a,c,0 => F a c
  | a,c,k+1 => F a (c+k+1) + lineSum F (a+1) c k

theorem line_end (F : Nat → Nat → Int) (a c k : Nat) :
    lineSum F a c (k+1) = F (a+k+1) c + lineSum F a (c+1) k := by
  induction k generalizing a c with
  | zero => simp [lineSum,Int.add_comm]
  | succ k ih =>
    rw [lineSum,ih, lineSum.eq_2 F a (c+1) k]
    rw [show c+(k+1)+1=c+1+k+1 by omega,show a+1+k+1=a+(k+1)+1 by omega]
    omega

def weightL (F : Nat → Nat → Int) : Nat → Nat → Nat → Int
  | a,c,0 => F a c
  | a,c,k+1 => lineSum F a c (k+1)+weightL F (a+1) c k
def weightR (F : Nat → Nat → Int) : Nat → Nat → Nat → Int
  | a,c,0 => F a c
  | a,c,k+1 => lineSum F a c (k+1)+weightR F a (c+1) k

theorem right_edge (F : Nat → Nat → Int) (a c k : Nat) :
    weightR F a c (k+1) = ((k:Int)+2)*F a (c+k+1) + weightR F (a+1) c k := by
  induction k generalizing c with
  | zero => simp [weightR,lineSum]; grind
  | succ k ih =>
    rw [weightR,ih,lineSum,weightR.eq_2 F (a+1) c k]
    rw [show c+1+k+1=c+(k+1)+1 by omega]
    grind

theorem conserve (F : Nat → Nat → Int) (a c k : Nat) :
    weightL F (a+1) c k + weightR F a (c+1) k =
       ((k:Int)+1)*lineSum F a c (k+1) := by
  induction k generalizing a with
  | zero => simp [weightL,weightR,lineSum,Int.add_comm]
  | succ k ih =>
    rw [weightL,right_edge,Int.add_assoc,Int.add_left_comm _ (_ * _)]
    have z := ih (a+1)
    rw [lineSum.eq_2 F a c (k+1),show c+1+k+1=c+(k+1)+1 by omega]
    grind

variable {n : Nat} {f : Test n}
def pairMinor (i j u v : Fin n) (f : Test n) (w : Steps n) (a c : Nat) :=
  minor [j,v] [(a,i),(c,u)] f w

theorem two_formula (h : Skew f) (i j u v : Fin n) (w : Steps n) (k a c : Nat) :
    two i j u v a c (List.replicate k 1) f w =
      factor k * lineSum (pairMinor i j u v f w) a c k := by
  let F := pairMinor i j u v f w
  have step : ∀ k a c b : Nat, 0 < b →
      two i j u v a c (b::List.replicate k 1) f w =
      -(factor k * (weightL F (a+b) c k + weightR F a (c+b) k)) := by
    intro k
    induction k with
    | zero =>
      intro a c b pos
      rw [two_step h pos]
      simp [two,close,bumps,factor,weightL,weightR,F,pairMinor]
    | succ k ih =>
      have same (a c : Nat) :
          two i j u v a c (List.replicate (k+1) 1) f w =
          factor (k+1) * lineSum F a c (k+1) := by
        rw [List.replicate_succ,ih a c 1 (by decide),conserve, factor]
        grind
      intro a c b pos
      rw [two_step h pos,same_bumps b (k+1) (fun l => two i j u v a c l f w)
        (fun _ _ e => two_perm h i j u v a c w e),same,same]
      simp only
      rw [ih a c (1+b) (by omega),weightL,weightR,factor]
      rw [show a+(1+b)=a+b+1 by omega,show c+(1+b)=c+b+1 by omega]
      grind
  cases k with
  | zero => simp [two,close,lineSum,pairMinor,factor]
  | succ k =>
    rw [List.replicate_succ,step _ _ _ 1 (by decide),conserve,factor]
    unfold F
    grind

theorem two_vanish (h : Skew f) (i j u v : Fin n) (w : Steps n)
    (k : Nat) (lt : n < k+2) :
    lineSum (pairMinor i j u v f w) 0 0 k = 0 := by
  have e := two_tall h i j u v 0 0 (List.replicate k 1) w (by simpa)
  rw [two_formula h] at e
  exact (Int.mul_eq_zero.mp e).resolve_left (factor_ne k)

#print axioms two_vanish
end MatrixWords.AL
