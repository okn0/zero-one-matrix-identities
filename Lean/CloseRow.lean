import EvenMinors

/-! Closing one row of a minor. The diagonal term is a trace and
vanishes. Every other term adds the exponent of the removed row
to one of the remaining rows. -/
namespace MatrixWords.AL

variable {n : Nat} {A : Type} {f : Test n} {b : Nat}

def bumps (next : A → A) : List A → (List A → Int) → Int
  | [], _ => 0
  | x::l, F => F (next x::l) + bumps next l (fun t => F (x::t))

theorem bumps_pick (next : A → A) (l : List A) {F : List A → Int} (sk : Skew F) :
    pick l (fun a s => F (next a::s)) = bumps next l F := by
  induction l generalizing F with
  | nil => rfl
  | cons a l ih =>
    rw [pick,bumps,← ih (sk.head a)]
    have eq : pick l (fun b s => F (next b::a::s)) =
        -pick l (fun b s => F (a::next b::s)) := by
      rw [← pick_neg]
      exact pick_agree _ _ _ (fun b s _ => sk [] _ _ _)
    rw [eq,Int.sub_neg]

def boost (b : Nat) (x : Start n) : Start n := (x.1+b,x.2)

theorem close_row (h : Skew f) (pos : 0 < b) (C : List (Fin n)) (r : List (Start n))
    (w : Steps n) :
    total (fun t => minor (t::C) ((b,t)::r) f w) (List.finRange n) =
    -bumps (boost b) r (fun s => minor C s f w) := by
  simp only [minor,pick]
  rw [tot_sub,trace_even (minor_skew h C r) pos,Int.zero_sub,
    pick_total,← bumps_pick _ _ (rows_skew C f w)]
  congr 1
  exact pick_agree _ _ _ (fun p s _ => extend_row h _ _ _ C s w)

theorem bound_distinct [DecidableEq A] {l r : List A} (nd : l.Nodup)
    (sub : l ⊆ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨ne,ns⟩ := List.nodup_cons.mp nd
    have ha := sub List.mem_cons_self
    have lt := ih ns (r:=r.erase a) (fun x hx =>
      (List.mem_erase_of_ne (fun eq : x = a => ne (eq ▸ hx))).mpr
        (sub (List.mem_cons_of_mem a hx)))
    rw [List.length_erase_of_mem ha] at lt
    have pos := List.length_pos_of_mem ha
    rw [List.length_cons]
    omega

theorem tall_minor (h : Skew f) (C : List (Fin n)) (r : List (Start n))
    (w : Steps n) (tall : n < C.length) : minor C r f w = 0 := by
  apply Classical.byContradiction
  intro nz
  have nd := (columns_skew h r w).nodup (l:=C) nz
  have len := bound_distinct (r:=List.finRange n) nd (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at len
  omega

/-- Close k rows with exponents l. The final open row goes from i to j. -/
def close (i j : Fin n) (a : Nat) :
    List Nat → (List (Fin n) → List (Start n) → Int) → Int
  | [], F => F [j] [(a,i)]
  | b::l, F => total (fun t =>
      close i j a l (fun C r => F (t::C) ((b,t)::r))) (List.finRange n)

variable {i j : Fin n} {a : Nat} {l : List Nat}
  {F G : List (Fin n) → List (Start n) → Int}

theorem close_agree (eq : ∀ C r, C.length = l.length+1 → F C r = G C r) :
    close i j a l F = close i j a l G := by
  induction l generalizing F G with
  | nil => exact eq _ _ rfl
  | cons b l ih =>
    rw [close,close]
    apply tot_congr
    intro t _
    apply ih
    intro C r len
    exact eq _ _ (by simp [len])

theorem close_zero (i j : Fin n) (a : Nat) (l : List Nat) :
    close i j a l (fun _ _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [close]; exact tot_zero (fun _ _ => ih)

theorem close_neg (i j : Fin n) (a : Nat) (l : List Nat) (F : List (Fin n) → List (Start n) → Int) :
    close i j a l (fun C r => -F C r) = -close i j a l F := by
  induction l generalizing F with
  | nil => rfl
  | cons b l ih =>
    rw [close,close,← tot_neg]
    exact tot_congr (fun t _ => ih (fun C r => F (t::C) ((b,t)::r)))

theorem close_add (i j : Fin n) (a : Nat) (l : List Nat)
    (F G : List (Fin n) → List (Start n) → Int) :
    close i j a l (fun C r => F C r+G C r) = close i j a l F+close i j a l G := by
  induction l generalizing F G with
  | nil => rfl
  | cons b l ih =>
    rw [close,close,close,← tot_add]
    exact tot_congr (fun t _ => ih (fun C r => F (t::C) ((b,t)::r))
      (fun C r => G (t::C) ((b,t)::r)))

theorem close_total (i j : Fin n) (a : Nat) (l : List Nat)
    (u : List A) (H : A → List (Fin n) → List (Start n) → Int) :
    total (fun t => close i j a l (H t)) u =
      close i j a l (fun C r => total (fun t => H t C r) u) := by
  induction u with
  | nil => exact (close_zero _ _ _ _).symm
  | cons t u ih =>
    simp only [total_cons,ih]
    exact (close_add _ _ _ _ _ _).symm

theorem bumps_total (b : Nat) (l : List Nat) (u : List A)
    (H : A → List Nat → Int) :
    total (fun t => bumps (·+b) l (H t)) u =
    bumps (·+b) l (fun s => total (fun t => H t s) u) := by
  induction l generalizing H with
  | nil => exact tot_zero (fun _ _ => rfl)
  | cons a l ih =>
    simp only [bumps]
    rw [tot_add,ih _]

theorem close_bumps (i j : Fin n) (a b : Nat) (l : List Nat)
    (F : List (Fin n) → List (Start n) → Int) :
    close i j a l (fun C r => bumps (boost b) r (F C)) =
      close i j (a+b) l F + bumps (·+b) l (fun s => close i j a s F) := by
  induction l generalizing F with
  | nil => simp [bumps,close,boost]
  | cons x l ih =>
    let V := List.finRange n
    let H (t : Fin n) := fun C r => F (t::C) ((x,t)::r)
    have step (t : Fin n) :
        close i j a l (fun C r => bumps (boost b) ((x,t)::r) (F (t::C))) =
          close i j a l (fun C r => F (t::C) ((x+b,t)::r)) +
          (close i j (a+b) l (H t) + bumps (·+b) l (fun s => close i j a s (H t))) := by
      rw [← ih (H t),← close_add]
      rfl
    rw [close]
    simp only [step]
    rw [tot_add,tot_add,bumps_total b l V (fun t s => close i j a s (H t)),bumps]
    simp only [close,H,V]
    omega

#print axioms close_row
#print axioms tall_minor
#print axioms close_bumps
end MatrixWords.AL
