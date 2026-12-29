import OrderedWalk

/-!
A second suffix rank, incorporating a tag from the next piece of the
word. For a fixed name the two tables list one ending per cut option.
Duplicates are allowed. The second multiplier increases on deletion,
which forbids repeated labelled edges even at a shared source.
-/
namespace MatrixWords.Binary

structure Ranking where
  p : Nat
  J : Nat
  R : Nat
  f : Nat
  bare : Table
  tagged : Table
  bsize : bare.length ≤ p
  tsize : tagged.length ≤ p

namespace Ranking

def penalty (D : Ranking) := D.J * D.p
def jump (D : Ranking) := D.penalty + 1
def scale (D : Ranking) := 2*(D.R + D.J*D.penalty + 1)
def factor (D : Ranking) (u : Word) := D.J+1-u.length
def place (D : Ranking) (u η : Word) :=
  D.scale * rank D.bare u + D.factor u * rank D.tagged (u++η)

structure Valid (D : Ranking) (u η : Word) : Prop where
  ending : occurs D.bare u
  tag : occurs D.tagged (u++η)
  short : u.length ≤ D.J
  size : η.length = D.f

variable {D : Ranking} {u v η θ : Word} {a : Nat}

theorem Valid.tail (ok : D.Valid (a::u) η) : D.Valid u η :=
  ⟨occurs_tail ok.ending,occurs_tail ok.tag,
   by have := ok.short; simp at this; omega,ok.size⟩

theorem decorated (x : D.Valid u η) (y : D.Valid v θ)
    (len : u.length = v.length) : (u++η).length = (v++θ).length := by
  simp [len,x.size,y.size]

theorem forget {a b : Word} (len : u.length = v.length) (le : u++a ≤ v++b) :
    u ≤ v := by
  apply List.not_lt.mp
  intro lt
  exact List.not_lt.mpr le (strict_extend lt len.symm b a)

theorem same_decoration (len : u.length = v.length) (e : u++η = v++θ) :
    u = v ∧ η = θ := by
  have eq := List.le_antisymm (forget len (List.le_iff_lt_or_eq.mpr (Or.inr e)))
    (forget len.symm (List.le_iff_lt_or_eq.mpr (Or.inr e.symm)))
  subst v
  exact ⟨rfl,List.append_cancel_left e⟩

theorem same_tag_order (u : Word) (h : u++η < u++θ) : η < θ := by
  induction u with
  | nil => exact h
  | cons a u ih => exact ih (List.cons_lt_cons_self.mp h)

theorem naked_mono (D : Ranking) (len : u.length = v.length) (le : u ≤ v) :
    rank D.bare u ≤ rank D.bare v := by
  rcases List.le_iff_lt_or_eq.mp le with lt|rfl
  · exact rank_mono _ len lt
  · exact Nat.le_refl _

theorem strict (x : D.Valid u η) (y : D.Valid v θ)
    (len : u.length = v.length) (lt : u++η < v++θ) :
    D.place u η < D.place v θ := by
  have first := Nat.mul_le_mul_left D.scale
    (naked_mono D len (forget len (List.le_iff_lt_or_eq.mpr (Or.inl lt))))
  have pos : 0 < D.factor u := by have := x.short; unfold factor; omega
  have second := Nat.mul_lt_mul_of_pos_left (rank_strict x.tag (decorated x y len) lt) pos
  have eq : D.factor v = D.factor u := by simp [factor,len]
  rw [place,place,eq]
  omega

theorem read (x : D.Valid u η) (y : D.Valid v θ)
    (len : u.length = v.length) (le : D.place u η ≤ D.place v θ) : u++η ≤ v++θ := by
  apply List.not_lt.mp
  exact fun lt => Nat.not_lt_of_le le (strict y x len.symm lt)

theorem large (x : D.Valid u η) (y : D.Valid v θ)
    (len : u.length = v.length) (lt : u < v) :
    D.place u η + D.scale ≤ D.place v θ := by
  have first := Nat.mul_le_mul_left D.scale (rank_strict x.ending len lt)
  have second := Nat.mul_le_mul_left (D.factor u)
    (rank_mono D.tagged (decorated x y len) (strict_extend lt len η θ))
  have eq : D.factor v = D.factor u := by simp [factor,len]
  change D.scale * (rank D.bare u + 1) ≤ _ at first
  rw [Nat.mul_succ] at first
  rw [place,place,eq]
  omega

theorem limited (D : Ranking) (η : Word) (pos : 0 < u.length) :
    D.factor u * rank D.tagged (u++η) ≤ D.penalty :=
  Nat.mul_le_mul (by unfold factor; omega)
    (Nat.le_trans (rank_bound _ _) D.tsize)

theorem small (D : Ranking) (η θ : Word) (pos : 0 < u.length) :
    D.place u η ≤ D.place u θ + D.penalty := by
  have := limited D η pos
  unfold place
  omega

theorem bound (D : Ranking) (η : Word) (pos : 0 < u.length) :
    D.place u η ≤ (D.scale + D.J) * D.p := by
  rw [place,Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans (rank_bound _ _) D.bsize))
    (limited D η pos)

/-- A strictly positive decorated gap strictly increases under
erasure of a common letter. Written with no subtraction. -/
theorem bigger (x : D.Valid (a::u) η) (y : D.Valid (a::v) θ)
    (len : u.length = v.length) (lt : u++η < v++θ) :
    D.place (a::v) θ + D.place u η < D.place (a::u) η + D.place v θ := by
  have size := decorated x.tail y.tail len
  have first := Nat.mul_le_mul_left D.scale (rank_gap D.bare a len
    (forget len (List.le_iff_lt_or_eq.mpr (Or.inl lt))))
  have tagGap := rank_gap D.tagged a size (List.le_iff_lt_or_eq.mpr (Or.inl lt))
  have second := Nat.mul_le_mul_left (D.factor (a::u)) tagGap
  have strictGap := rank_strict x.tail.tag size lt
  have level : D.factor u = D.factor (a::u) + 1 := by
    have := x.short
    simp only [factor,List.length_cons] at *
    omega
  have now : D.factor (a::v) = D.factor (a::u) := by simp [factor,len]
  have next : D.factor v = D.factor u := by simp [factor,len]
  simp only [Nat.mul_add] at first second
  simp only [place,List.cons_append,now,next,level,Nat.succ_mul]
  omega

theorem gap (x : D.Valid (a::u) η) (y : D.Valid (a::v) θ)
    (len : u.length = v.length) (le : D.place (a::u) η ≤ D.place (a::v) θ) :
    D.place (a::v) θ + D.place u η ≤ D.place (a::u) η + D.place v θ ∧
    (D.place (a::v) θ + D.place u η = D.place (a::u) η + D.place v θ →
      u = v ∧ η = θ) := by
  have h := read x y (by simp [len]) le
  rcases List.le_iff_lt_or_eq.mp h with lt | eq
  · have b := bigger x y len (List.cons_lt_cons_self.mp lt)
    exact ⟨Nat.le_of_lt b,fun e => False.elim ((Nat.ne_of_lt b) e)⟩
  · obtain ⟨rfl,rfl⟩ := same_decoration len (List.cons.inj eq).2
    exact ⟨Nat.le_refl _,fun _ => ⟨rfl,rfl⟩⟩

theorem no_duplicate {b c : Nat} (x : D.Valid (a::u) η) (y : D.Valid (a::v) θ)
    (len : u.length = v.length)
    (src : b + D.place (a::u) η = c + D.place (a::v) θ)
    (dst : b + D.place u η = c + D.place v θ) :
    b = c ∧ u = v ∧ η = θ := by
  rcases Nat.le_total (D.place (a::u) η) (D.place (a::v) θ) with le|le
  · obtain ⟨rfl,rfl⟩ := (gap x y len le).2 (by omega)
    exact ⟨by omega,rfl,rfl⟩
  · obtain ⟨rfl,rfl⟩ := (gap y x len.symm le).2 (by omega)
    exact ⟨by omega,rfl,rfl⟩

#print axioms large
#print axioms small
#print axioms bound
#print axioms gap
#print axioms no_duplicate
end Ranking
end MatrixWords.Binary
