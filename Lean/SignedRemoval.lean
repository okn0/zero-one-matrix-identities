import SparseSums

/-! Signed removal of one position. The function supplied to pick takes
the selected letter and the remaining list, in its original order.
Adjacent transpositions and two successive removals give the basic
cancellations used by the matrix identity proof. -/
namespace MatrixWords.AL

variable {A B : Type} {x y : A} {l r : List A}
  {f g : A → List A → Int}

def pick : List A → (A → List A → Int) → Int
  | [], _ => 0
  | a::s, h => h a s - pick s (fun b t => h b (a::t))

theorem pick_agree (l : List A) (f g : A → List A → Int)
    (eq : ∀ a s, l.Perm (a::s) → f a s = g a s) : pick l f = pick l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [pick,pick,eq _ _ (.refl _)]
    congr 1
    apply ih
    intro b t pe
    exact eq _ _ ((pe.cons a).trans (.swap _ _ _))

theorem pick_nil (l : List A) : pick l (fun _ _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [pick,ih]; rfl

theorem pick_vanish (l : List A) (f : A → List A → Int)
    (zero : ∀ a s, l.Perm (a::s) → f a s = 0) : pick l f = 0 :=
  (pick_agree _ _ _ zero).trans (pick_nil _)

theorem pick_add (l : List A) (f g : A → List A → Int) :
    pick l (fun a s => f a s+g a s) = pick l f + pick l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [pick,pick,pick,ih (fun b t => f b (a::t)) (fun b t => g b (a::t))]
    omega

theorem pick_sub (l : List A) (f g : A → List A → Int) :
    pick l (fun a s => f a s-g a s) = pick l f - pick l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [pick,pick,pick,ih (fun b t => f b (a::t)) (fun b t => g b (a::t))]
    omega

theorem pick_neg (l : List A) (f : A → List A → Int) :
    pick l (fun a s => -f a s) = -pick l f := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [pick,pick,ih (fun b t => f b (a::t))]
    omega

theorem pick_scale (l : List A) (k : Int) (f : A → List A → Int) :
    pick l (fun a s => k * f a s) = k * pick l f := by
  induction l generalizing f with
  | nil => exact (Int.mul_zero k).symm
  | cons a l ih =>
    rw [pick,pick,ih (fun b t => f b (a::t)),Int.mul_sub]

theorem pick_total (l : List A) (u : List B) (f : B → A → List A → Int) :
    total (fun i => pick l (f i)) u =
      pick l (fun a s => total (fun i => f i a s) u) := by
  induction u with
  | nil => exact (pick_nil _).symm
  | cons b u ih =>
    simp only [total_cons,ih]
    exact (pick_add _ _ _).symm

theorem pick_twice (l : List A) (h : A → A → List A → Int) :
    pick l (fun a s => pick s (h a)) =
      -pick l (fun b s => pick s (fun a => h a b)) := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih =>
    simp only [pick]
    rw [pick_sub l (fun b s => h b a s)
      (fun b s => pick s (fun c t => h b c (a::t)))]
    rw [pick_sub l (fun b s => h a b s)
      (fun b s => pick s (fun c t => h c b (a::t)))]
    have eq := ih (fun b c t => h b c (a::t))
    have e1 : pick l (fun b s => h a b s) = pick l (h a) := rfl
    have e2 : pick l (fun b s => h b a s) = pick l (fun b => h b a) := rfl
    omega

def Skew (F : List A → Int) : Prop :=
  ∀ (u : List A) (a b : A) (v : List A),
    F (u++a::b::v) = -F (u++b::a::v)

theorem Skew.head {F : List A → Int} (h : Skew F) (a : A) :
    Skew (fun w => F (a::w)) := fun u x y v => h (a::u) x y v

theorem pick_skew (h : ∀ a, Skew (f a)) : Skew (fun l => pick l f) := by
  intro u
  induction u generalizing f with
  | nil =>
    intro a b v
    simp only [List.nil_append,pick]
    have eq : pick v (fun c t => f c (a::b::t)) =
      -pick v (fun c t => f c (b::a::t)) := by
      rw [← pick_neg]
      exact pick_agree _ _ _ (fun c t _ => h c [] a b t)
    omega
  | cons c u ih =>
    intro a b v
    simp only [List.cons_append,pick]
    rw [h c u a b v]
    have e := ih (f:=fun d t => f d (c::t)) (fun d => (h d).head c) a b v
    dsimp only at e
    omega

theorem Skew.collision {F : List A → Int} (h : Skew F) (mem : x ∈ l) :
    F (x::l) = 0 := by
  induction l generalizing F with
  | nil => contradiction
  | cons a l ih =>
    have swap : F (x::a::l) = -F (a::x::l) := h [] x a l
    rcases List.mem_cons.mp mem with eq|sub
    · subst a; omega
    · have z : F (a::x::l) = 0 := ih (h.head a) sub
      omega

theorem Skew.nodup {F : List A → Int} (h : Skew F) (nz : F l ≠ 0) : l.Nodup := by
  induction l generalizing F with
  | nil => simp
  | cons a l ih =>
    exact List.nodup_cons.mpr ⟨fun mem => nz (h.collision mem),ih (h.head a) nz⟩

#print axioms pick_twice
#print axioms pick_skew
#print axioms Skew.nodup
end MatrixWords.AL
