import PathCancellations

/-! Discard paths whose polynomial is zero either by an adjacent
equality or by a zero factor in each summand. The support computation
uses vertex labels only, independently of the assigned integers. -/
namespace CentralWords

structure Flag where
  z : Int
  live : Bool
  ok : live = false → z = 0

namespace Flag
def edge (x : Label → Int) (i j : Label) : Flag :=
  ⟨x i - x j, i != j, by
    intro h
    have e : i=j := by simpa using h
    rw [e,Int.sub_self]⟩

instance : Add Flag where
  add f g := ⟨f.z+g.z,f.live || g.live,by
    intro h
    simp only [Bool.or_eq_false_iff] at h
    rw [f.ok h.1,g.ok h.2,Int.add_zero]⟩

instance : Sub Flag where
  sub f g := ⟨f.z-g.z,f.live || g.live,by
    intro h
    simp only [Bool.or_eq_false_iff] at h
    rw [f.ok h.1,g.ok h.2,Int.sub_self]⟩

instance : Mul Flag where
  mul f g := ⟨f.z*g.z,f.live && g.live,by
    intro h
    by_cases hf : f.live = false
    · rw [f.ok hf,Int.zero_mul]
    have f1 : f.live = true := by cases e : f.live <;> simp_all
    have hg : g.live = false := by simpa [f1] using h
    rw [g.ok hg,Int.mul_zero]⟩

def lifted (x : Label → Int) (u a b c d v : Label) : Flag :=
  let A:=edge x a b
  let B:=edge x a c
  let C:=edge x a d
  let D:=edge x b c
  let E:=edge x b d
  let F:=edge x c d
  let H:=B+E
  let L:=fun s => edge x s b * edge x s c * edge x s d
  let M:=fun s => edge x s a * edge x s c * edge x s d
  let N:=fun s => edge x s a * edge x s b * edge x s d
  let O:=fun s => edge x s a * edge x s b * edge x s c
  L u*(D*E*F*(A+(B+B)+C))*L v - M u*(B*E*F*H)*L v - M u*(B*C*D*F)*M v +
  N u*(B*C*E*F)*L v - N u*(C*D*(A*B+E*F))*M v - N u*(A*C*D*E)*N v +
  O u*(A*B*C*E)*M v - O u*(A*B*E*H)*N v + O u*(A*B*D*(C+(E+E)+F))*O v

theorem sound (x : Label → Int) (u a b c d v : Label)
    (h : (lifted (fun _ => 0) u a b c d v).live = false) :
    P (x u) (x a) (x b) (x c) (x d) (x v) = 0 :=
  (lifted x u a b c d v).ok h
end Flag

def live : Path → Bool
  | (u,a,b,c,d,v) =>
    (a != b) && (b != c) && (c != d) && (Flag.lifted (fun _ => 0) u a b c d v).live

theorem dead (x : Label → Int) (Y : ZM 4) (w : Path) (h : live w = false) :
    weight x Y w = 0 := by
  obtain ⟨u,a,b,c,d,v⟩ := w
  unfold weight
  rw [marks,nine_equation]
  suffices P (x u) (x a) (x b) (x c) (x d) (x v) = 0 by rw [this,Int.zero_mul]
  by_cases hab : a = b
  · subst b; exact adjacent1 _ _ _ _ _
  by_cases hbc : b = c
  · subst c; exact adjacent2 _ _ _ _ _
  by_cases hcd : c = d
  · subst d; exact adjacent3 _ _ _ _ _
  apply Flag.sound
  simpa [live,hab,hbc,hcd] using h

end CentralWords
