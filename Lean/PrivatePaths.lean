import SeriesRealization

/-!
Private paths as lists of residual series. A word u placed in front of
a series f creates exactly |u| new positions. Derivatives use the next
position, or at the end a sublist of the ambient positions. Thus the
construction also permits a fork only at the end of a common prefix.
-/
namespace MatrixWords.Binary

variable {V W U Y X : List Series} {f g : Series} {a b : Nat} {u v w : Word}

def delay : Word → Series → Series
 | [], f => f
 | a::u, f => fun w => match w with
   | [] => 0
   | b::v => if b = a then delay u f v else 0

@[simp] theorem delay_nil (f : Series) : delay [] f = f := rfl

@[simp] theorem delay_cons (a b : Nat) (u : Word) (f : Series) (w : Word) :
    delay (a::u) f (b::w) = if b = a then delay u f w else 0 := rfl

theorem delay_append (u v : Word) (f : Series) :
    delay (u++v) f = delay u (delay v f) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    funext w
    cases w with
    | nil => rfl
    | cons b w => simp only [List.cons_append,delay_cons,ih]

theorem shift_delay (a b : Nat) (u : Word) (f : Series) :
    shift b (delay (a::u) f) = if b=a then delay u f else silent := by
  funext w
  by_cases eq : b=a <;> simp [shift,eq,silent,originVec]

theorem too_long (gt : w.length < u.length) (f : Series) : delay u f w = 0 := by
  induction u generalizing w with
  | nil => simp at gt
  | cons a u ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      have lt : w.length < u.length := Nat.lt_of_succ_lt_succ gt
      simp [ih lt]

theorem delay_test (u : Word) (f : Series) (w : Word) :
    delay u f w = if w.take u.length = u then f (w.drop u.length) else 0 := by
  induction u generalizing w with
  | nil => simp
  | cons a u ih =>
    cases w with
    | nil => simp [delay]
    | cons b w =>
      by_cases eq : b=a <;> simp [ih,eq]

theorem delay_sum {A : Type} (u : Word) (l : List A)
    (c : A → Int) (F : A → Series) (w : Word) :
    delay u (fun v => total (fun i => c i * F i v) l) w =
      total (fun i => c i * delay u (F i) w) l := by
  rw [delay_test]
  split
  next h =>
    apply tot_congr
    intro i _
    rw [delay_test,if_pos h]
  next h =>
    symm
    apply tot_zero
    intro i _
    rw [delay_test,if_neg h,Int.mul_zero]

def Aux (V U : List Series) := ∀ g ∈ U, Good (V++U) g

theorem Aux.empty (V : List Series) : Aux V [] := by simp [Aux]

theorem Aux.raise (ok : Aux V U) (sub : V.Sublist W) : Aux W U :=
  fun g hg => (ok g hg).raise (sub.append_right U)

theorem Aux.extend (ok : Aux V U) (more : Aux (V++U) W) :
    Aux V (U++W) := by
  intro g hg
  rw [← List.append_assoc]
  rcases List.mem_append.mp hg with h|h
  · exact (ok _ h).raise (List.sublist_append_left _ _)
  · exact more _ h

theorem Aux.add (ok : Aux V U) (ok' : Aux V W) : Aux V (U++W) :=
  ok.extend (ok'.raise (List.sublist_append_left _ _))

theorem Aux.join {A : Type} (l : List A) (T : A → List Series)
    (ok : ∀ i ∈ l, Aux V (T i)) : Aux V (l.flatMap T) := by
  induction l with
  | nil => exact .empty _
  | cons a l ih =>
    exact (ok _ List.mem_cons_self).add
      (ih (fun i hi => ok i (List.mem_cons_of_mem _ hi)))

def stairs : Word → Series → List Series
  | [], _ => []
  | a::u, f => delay (a::u) f :: stairs u f

@[simp] theorem stairs_size (u : Word) (f : Series) :
    (stairs u f).length = u.length := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [stairs,ih]

theorem arrival (pos : 0 < u.length) (f : Series) : delay u f ∈ stairs u f := by
  cases u with
  | nil => contradiction
  | cons => exact List.mem_cons_self

theorem draw_chain (u : Word) (take : Draw V f) :
    Draw (V++stairs u f) (delay u f) := by
  cases u with
  | nil => simpa [stairs] using take
  | cons a u => exact .single (List.mem_append_right _ List.mem_cons_self)

theorem wire (u : Word) (take : Draw V f) : Aux V (stairs u f) := by
  induction u with
  | nil => exact .empty _
  | cons a u ih =>
    have sub : (V++stairs u f).Sublist (V++stairs (a::u) f) :=
      (List.Sublist.cons _ (List.Sublist.refl _)).append_left V
    intro g hg
    rcases List.mem_cons.mp hg with rfl | h
    · intro b
      rw [shift_delay]
      split
      · exact (draw_chain u take).raise sub
      · exact .zero _
    · exact (ih _ h).raise sub

theorem independent (long : 2 ≤ u.length) (f : Series) :
    Good (stairs u f) (delay u f) := by
  cases u with
  | nil => simp at long
  | cons a u =>
    intro b
    rw [shift_delay]
    split
    · exact .single (List.mem_cons_of_mem _ (arrival (by simp at long; omega) _))
    · exact .zero _

#print axioms wire
#print axioms independent
#print axioms delay_sum
end MatrixWords.Binary
