import AlternatingPaths

/-!
The entries in a row are even paths from the same source, with
a fixed length. The minors are alternating functions of the target
columns. The exponents may differ from row to row.
-/
namespace MatrixWords.AL

abbrev Start (n : Nat) := Nat × Fin n
variable {n d b : Nat} {i j : Fin n} {f : Test n} {w : Steps n}

def minor : List (Fin n) → List (Start n) → Test n → Test n
  | [], r, f => if r=[] then f else fun _ => 0
  | j::C, r, f => fun w => pick r (fun p t =>
      paths (2*p.1) p.2 j (minor C t f) w)

theorem minor_skew (h : Skew f) (C : List (Fin n)) (r : List (Start n)) :
    Skew (minor C r f) := by
  induction C generalizing r with
  | nil =>
    rw [minor]; split
    · exact h
    · intro _ _ _ _; rfl
  | cons j C ih =>
    intro u x y v
    simp only [minor,← pick_neg]
    apply pick_agree
    intro p t _
    exact paths_skew (ih t) _ _ _ _ _ _ _

theorem rows_skew (C : List (Fin n)) (f : Test n) (w : Steps n) :
    Skew (fun r => minor C r f w) := by
  induction C generalizing w with
  | nil =>
    intro u x y v
    have ha : u ++ x::y::v ≠ [] := by simp
    have hb : u ++ y::x::v ≠ [] := by simp
    simp [minor,ha,hb]
  | cons j C ih =>
    simp only [minor]
    apply pick_skew
    intro p u x y v
    have eq : minor C (u++x::y::v) f = fun z => -minor C (u++y::x::v) f z :=
      funext (fun z => ih z u x y v)
    dsimp only
    rw [eq,paths_neg]

theorem column_swap (h : Skew f) (a b : Fin n) (C : List (Fin n))
    (r : List (Start n)) (w : Steps n) :
    minor (a::b::C) r f w = -minor (b::a::C) r f w := by
  let L := fun (p q : Start n) (t : List (Start n)) =>
    paths (2*p.1) p.2 a (paths (2*q.1) q.2 b (minor C t f)) w
  have open_col (x y : Fin n) :
      minor (x::y::C) r f w =
      pick r (fun p s => pick s (fun q t =>
        paths (2*p.1) p.2 x (paths (2*q.1) q.2 y (minor C t f)) w)) := by
    simp only [minor]
    apply pick_agree
    intro p s _
    exact paths_pick _ _ _ s (fun q t => paths (2*q.1) q.2 y (minor C t f)) w
  rw [open_col,open_col]
  apply Eq.trans (pick_twice r L)
  congr 1
  apply pick_agree
  intro q s _
  apply pick_agree
  intro p t _
  exact paths_comm (minor_skew h C t) _ _ _ _ _ _ _

theorem columns_skew (h : Skew f) (r : List (Start n)) (w : Steps n) :
    Skew (fun C => minor C r f w) := by
  intro u
  induction u generalizing r w with
  | nil => exact fun _ _ _ => column_swap h _ _ _ _ _
  | cons j u ih =>
    intro a b C
    simp only [List.cons_append,minor,← pick_neg]
    apply pick_agree
    intro p t _
    have eq : minor (u++a::b::C) t f = fun z => -minor (u++b::a::C) t f z :=
      funext (fun z => ih t z a b C)
    rw [eq,paths_neg]

/-- An open path ending at the source of the first row is absorbed
into that row, adding its length. -/
theorem extend_row (h : Skew f) (d b : Nat) (i : Fin n) (C : List (Fin n))
    (r : List (Start n)) (w : Steps n) :
    total (fun t => paths (2*d) i t (minor C ((b,t)::r) f) w) (List.finRange n) =
    minor C ((d+b,i)::r) f w := by
  induction C generalizing r w with
  | nil => simp only [minor,List.cons_ne_nil,if_false,paths_zero]; exact tot_zero (fun _ _ => rfl)
  | cons j C ih =>
    let V := List.finRange n
    have one :
        total (fun t => paths (2*d) i t (paths (2*b) t j (minor C r f)) w) V =
        paths (2*(d+b)) i j (minor C r f) w := by
      rw [Nat.mul_add,← paths_comp (2*b) (2*d) i j (minor C r f) w]
      exact tot_congr (fun _ _ => paths_comm (minor_skew h C r) _ _ _ _ _ _ _)
    have step (p : Start n) (s : List (Start n)) :
        total (fun t => paths (2*d) i t
          (paths (2*p.1) p.2 j (minor C ((b,t)::s) f)) w) V =
        paths (2*p.1) p.2 j (minor C ((d+b,i)::s) f) w := by
      let K := fun (t : Fin n) => paths (2*d) i t (minor C ((b,t)::s) f)
      have eq : (fun u => total (fun t => K t u) V) = minor C ((d+b,i)::s) f :=
        funext (ih s)
      rw [← eq,paths_total _ _ _ _ K]
      exact tot_congr (fun t _ => paths_comm (minor_skew h _ _) _ _ _ _ _ _ _)
    have move (t : Fin n) := paths_pick (2*d) i t r
      (fun p s => paths (2*p.1) p.2 j (minor C ((b,t)::s) f)) w
    simp only [minor,pick,paths_sub,move]
    rw [tot_sub,one,pick_total r V]
    congr 1
    exact pick_agree _ _ _ (fun p s _ => step p s)

#print axioms rows_skew
#print axioms columns_skew
#print axioms extend_row
end MatrixWords.AL
