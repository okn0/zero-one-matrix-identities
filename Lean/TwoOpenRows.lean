import AlternatingWalks

/-! The determinant contraction with two distinguished rows.
The arguments use signed integer tests, including at repeated edges. -/
namespace MatrixWords.AL
variable {n : Nat} {f : Test n} {w : Steps n} {l s : List Nat} {b : Nat}

theorem bump_tail {A : Type} (N : A → A) (r : List A) (x : A)
    (F : List A → Int) :
    bumps N (r++[x]) F = bumps N r (fun t => F (t++[x])) + F (r++[N x]) := by
  induction r generalizing F with
  | nil => simp [bumps]
  | cons a r ih =>
    simp only [List.cons_append,bumps,ih (fun t => F (a::t))]
    omega

def two (i j u v : Fin n) (a c : Nat) (l : List Nat) (f : Test n) (w : Steps n) :=
  close i j a l (fun C r => minor (C++[v]) (r++[(c,u)]) f w)

theorem two_step (h : Skew f) (pos : 0 < b)
    (i j u v : Fin n) (a c : Nat) (l : List Nat) (w : Steps n) :
    two i j u v a c (b::l) f w =
    -(two i j u v (a+b) c l f w + bumps (·+b) l (fun s => two i j u v a c s f w)
        + two i j u v a (c+b) l f w) := by
  unfold two
  rw [close,close_total]
  simp only [List.cons_append,close_row h pos,bump_tail]
  rw [close_neg,close_add]
  have e := close_bumps i j a b l (fun C r => minor (C++[v]) (r++[(c,u)]) f w)
  rw [e]
  rfl

theorem two_tall (h : Skew f) (i j u v : Fin n)
    (a c : Nat) (l : List Nat) (w : Steps n) (lt : n < l.length+2) :
    two i j u v a c l f w = 0 := by
  unfold two
  rw [← close_zero i j a l]
  apply close_agree
  intro C r len
  exact tall_minor h _ _ _ (by simp [len]; omega)

theorem permute_close (i j : Fin n) (a : Nat)
    (F : List (Fin n) → List (Start n) → Int)
    (swap : ∀ U x y V R c d S,
      F (U++x::y::V) (R++c::d::S) = F (U++y::x::V) (R++d::c::S))
    (pe : l.Perm s) : close i j a l F = close i j a s F := by
  induction pe generalizing F with
  | nil => rfl
  | cons k pe ih =>
    rw [close,close]
    apply tot_congr
    intro t _
    apply ih
    exact fun U x y V R c d S => swap (t::U) x y V ((k,t)::R) c d S
  | swap p q tail =>
    simp only [close]
    rw [tot_swap]
    apply tot_congr
    intro t _
    apply tot_congr
    intro r _
    apply close_agree
    intro C A _
    exact swap [] _ _ C [] _ _ A
  | trans _ _ ih1 ih2 => exact (ih1 F swap).trans (ih2 F swap)

theorem two_perm (h : Skew f) (i j u v : Fin n) (a c : Nat)
    (w : Steps n) (pe : l.Perm s) :
    two i j u v a c l f w = two i j u v a c s f w := by
  apply permute_close _ _ _ _ _ pe
  intro U x y V R d e S
  simp only [List.append_assoc,List.cons_append]
  apply Eq.trans (columns_skew h (R++d::e::(S++[(c,u)])) w U x y (V++[v]))
  exact (congrArg Neg.neg (rows_skew (U++y::x::(V++[v])) f w R d e (S++[(c,u)]))).trans (Int.neg_neg _)

theorem same_bumps (b k : Nat) (F : List Nat → Int)
    (sym : ∀ l s : List Nat, l.Perm s → F l = F s) :
    bumps (·+b) (List.replicate k 1) F =
      match k with
      | 0 => 0
      | m+1 => ((m:Int)+1)*F ((1+b)::List.replicate m 1) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,bumps]
    rw [ih (fun t => F (1::t)) (fun s t p => sym _ _ (p.cons 1))]
    cases k with
    | zero => simp
    | succ m =>
      simp only [List.replicate_succ]
      rw [sym (1::(1+b)::List.replicate m 1) _ (.swap _ _ _)]
      grind

end MatrixWords.AL
