import CycleMatrices

/-!
A private interval and a single ordinary letter share one interface.
Every passage with r turns consumes the stated number of letters.
The length test is expressed in the integer span of joint evaluations,
so the same choice of the local graph is used at every visit.
-/
namespace MatrixWords.Binary

structure Device where
  pre : Word
  block : Word
  post : Word
  goal : Nat
  budget : Nat
  legal : (Nat → Int) → Prop
  start : 0 < pre.length
  progress : 0 < block.length

namespace Device
def spelling (D : Device) := passage D.pre D.block D.post
def original (D : Device) := D.spelling D.goal
def cost (D : Device) := bill (D.pre.length + D.post.length) D.block.length
def applyTo (D : Device) := transfer D.pre D.block D.post
def policy (D : Device) (g : List Nat → Int) := ∃ x, D.legal x ∧ g = mon x

def Selects (D : Device) : Prop :=
  ∃ g, Span D.policy g ∧ ∀ l, D.cost l ≤ D.original.length →
    g l = if l = [D.goal] then 1 else 0

def Builds (D : Device) (a : Nat) : Prop :=
  ∀ x, D.legal x → ∀ (V : List Series) (f : Series), f ∈ V →
    D.applyTo x f = delay [a] f ∨ Attached V D.budget (D.applyTo x f)

variable {D : Device} {r k p m cap H N : Nat} {u B v w : Word}

@[simp] theorem size (D : Device) (r : Nat) :
    (D.spelling r).length = D.pre.length + D.post.length + r*D.block.length := by
  simp only [spelling,passage,List.length_append,copies_size]
  omega

theorem pay (D : Device) (r : Nat) :
    r < (D.spelling r).length := by
  have := Nat.le_mul_of_pos_right r D.progress
  have := D.start
  rw [size]
  omega

@[simp] theorem charge (D : Device) (r : Nat) (l : List Nat) :
    D.cost (r::l) = (D.spelling r).length + D.cost l := by
  simp only [size,cost,bill,List.length_cons,List.sum_cons,Nat.succ_mul,Nat.add_mul]
  omega

@[simp] theorem fixed_cost (D : Device) : D.cost [D.goal] = D.original.length := by
  rw [charge]; simp [original,cost,bill]

def firstOnly (r : Nat) : Int := if r=0 then 1 else 0

theorem loop_off (B : Word) (g : Series) : transfer u B v (originVec Nat) g = silent := by
  rw [transfer,loop_empty]
  funext w
  rw [delay_test]; split <;> rfl

theorem loop_first (B : Word) (g : Series) : transfer u B [] firstOnly g = delay u g := by
  have e : loopF B firstOnly g = g := by
    funext w
    rw [loopF,loopSum,tot_single _ List.nodup_range
      (List.mem_range.mpr (Nat.zero_lt_succ w.length))]
    · change firstOnly 0 * g w = _
      simp [firstOnly]
    · intro i _ h
      simp [firstOnly,h]
  rw [transfer,delay_nil,e]

def plain (w : Word) (hw : 0 < w.length) : Device where
  pre := w
  block := [0]
  post := []
  goal := 0
  budget := if w.length = 1 then 0 else w.length
  legal x := x = originVec Nat ∨ x = firstOnly
  start := hw
  progress := Nat.le_refl _

theorem plain_original (hw : 0 < w.length) :
    (plain w hw).original = w := by simp [original,spelling,passage,plain,copies]

theorem plain_selects (hw : 0 < w.length) : (plain w hw).Selects := by
  have yes : (plain w hw).policy (mon firstOnly) := ⟨_,Or.inr rfl,rfl⟩
  have no : (plain w hw).policy (mon (originVec Nat)) := ⟨_,Or.inl rfl,rfl⟩
  refine ⟨_,.sub (.basic yes) (.basic no),?_⟩
  intro l fit
  rw [plain_original] at fit
  simp only [cost,bill,plain,List.length_nil,List.length_cons,
    Nat.add_zero] at fit
  cases l with
  | nil => rfl
  | cons r l =>
    rw [List.length_cons,Nat.succ_mul,List.sum_cons] at fit
    have zero := Nat.le_of_mul_le_mul_right (by omega : l.length*w.length ≤ 0*w.length) hw
    have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero zero)
    subst l
    simp [minus,plain,mon,firstOnly,originVec]

theorem plain_builds {a : Nat} (hw : 0 < w.length)
    (letter : w.length = 1 → w = [a]) : (plain w hw).Builds a := by
  intro x hx V f hf
  rcases hx with rfl|rfl
  · right
    change Attached V _ (transfer w [0] [] (originVec Nat) f)
    rw [loop_off]
    exact ⟨[],Nat.zero_le _,Aux.empty _,Good.silent _⟩
  · change transfer w [0] [] firstOnly f = _ ∨ Attached V _ (transfer w [0] [] firstOnly f)
    rw [loop_first]
    by_cases one : w.length = 1
    · exact Or.inl (by rw [letter one])
    · right
      simp only [plain,if_neg one]
      exact chain_attached (by omega) hf

def cycles (u B v : Word) (m p cap : Nat) (hu : 0 < u.length) (hb : 0 < B.length) :
    Device where
  pre := u
  block := B
  post := v
  goal := m
  budget := u.length + v.length + p*(cap*B.length)
  legal x := ∃ l : List (Periodic cap), l.length < p ∧ x = series action l
  start := hu
  progress := hb

theorem cycles_builds (a m p cap : Nat) (hu : 2 ≤ u.length)
    (hb : 0 < B.length) (hv : 2 ≤ v.length) :
    (cycles u B v m p cap (by omega) hb).Builds a := by
  rintro x ⟨l,lt,rfl⟩ V f hf
  right
  obtain ⟨L,len,s,t⟩ := periodic_attached hu hv hb hf l
  have le := Nat.mul_le_mul_right (cap*B.length) (Nat.le_of_lt lt)
  exact ⟨L,by simp only [cycles]; omega,s,t⟩

theorem cycles_selects (hu : 0 < u.length) (hb : 0 < B.length)
    (pos : 0 < H) (width : m < H*(N+1))
    (wide : (u.length+v.length) + m*B.length < p*(u.length+v.length)) :
    (cycles u B v m p (H+N) hu hb).Selects := by
  let D := cycles u B v m p (H+N) hu hb
  obtain ⟨g,hg,keep⟩ := cycle_selector pos width hb wide
  have sub : Span D.policy g := by
    apply Span.map (T:=fullTrial p (H+N)) (L:=id) rfl (fun _ _ => rfl) _ hg
    rintro _ ⟨l,short,rfl⟩
    exact .basic ⟨_,⟨l,short,rfl⟩,rfl⟩
  refine ⟨_,sub,fun l fit => keep l ?_⟩
  rw [original,size] at fit
  exact fit

#print axioms plain_builds
#print axioms plain_selects
#print axioms cycles_builds
#print axioms cycles_selects
end Device
end MatrixWords.Binary
