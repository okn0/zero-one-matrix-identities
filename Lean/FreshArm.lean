import EvenOperators

/-! Removing a fresh arm. The weighted degree is at most two
except for the term involving the product of all four letters. -/
namespace StarWords
open Lean.Grind
attribute [local instance] Semiring.natCast
variable {A : Type} {w : A → Nat} {p : Arm (Even A)} {g : Seed (Even A)}
open Even (wt)

structure Quiet (w : A → Nat) (g : Seed (Even A)) : Prop where
  a : wt w 0 g.a
  b : wt w 0 g.b
  c : wt w 0 g.c
  d : wt w 0 g.d
  j : wt w 0 g.j
  z : wt w 0 g.z
structure Quadratic (w : A → Nat) (k : Nat) (p : Arm (Even A)) : Prop where
  u : wt w k p.u
  v : wt w k p.v
  s : wt w k p.s
  t : wt w k p.t

namespace Quiet
theorem origin : Quiet w (.origin (Even A)) :=
  ⟨.zero,.zero,.zero,.zero,.one,.one⟩
variable (o : Quiet w g)
include o
theorem W : wt w 0 g.W := wt.one.sub o.d
theorem X : wt w 0 g.X := o.W.sub o.a
theorem H : wt w 0 g.H := o.W.mul o.j
theorem N : wt w 0 g.N := (o.X.add o.W).add (((wt.num 2).mul o.W).mul o.W)
theorem M : wt w 0 g.M := o.a.sub (o.W.mul o.W)
theorem B (k : Nat) : wt w 0 (g.B k) := o.j.mul (o.H.pow k)
theorem Y (k : Nat) : wt w 0 (g.Y k) :=
  ((((wt.nat k).add wt.one).mul o.N).mul o.j).sub ((wt.nat k).mul o.z)
theorem D (k : Nat) : wt w 0 (g.D k) := (o.B k).mul (o.Y k)
theorem T (k : Nat) : wt w 0 (g.T k) := (o.B k).mul o.M
theorem u (k : Nat) : wt w 0 (g.u k) := ((wt.nat k).add wt.one).mul o.H
theorem v (k : Nat) : wt w 0 (g.v k) := (((wt.nat k).add wt.one).mul o.j).mul o.c
theorem s (k : Nat) : wt w 0 (g.s k) := (((wt.nat k).add wt.one).mul o.j).mul o.b
theorem t (k : Nat) : wt w 0 (g.t k) :=
  ((((wt.nat k).add wt.one).mul o.j).mul (o.X.add o.W)).sub ((wt.nat k).mul o.z)
theorem yu (k : Nat) : wt w 0 (g.yu k) :=
  ((wt.nat k).add wt.one).mul (((o.N.mul o.j).mul o.H).sub o.j)
theorem yv (k : Nat) : wt w 0 (g.yv k) :=
  (((((wt.nat k).add wt.one).mul o.N).mul o.j).mul o.j).mul o.c
theorem ys (k : Nat) : wt w 0 (g.ys k) :=
  (((((wt.nat k).add wt.one).mul o.N).mul o.j).mul o.j).mul o.b
theorem yt (k : Nat) : wt w 0 (g.yt k) :=
  (((wt.nat k).add wt.one).mul ((((o.N.mul o.j).mul o.j).mul (o.X.add o.W)).sub
    (((wt.num 2).add ((wt.num 4).mul o.W)).mul o.j))).sub (((wt.nat k).mul o.z).mul o.z)
theorem grow (r : Quadratic w 0 p) : Quiet w (g.grow p) := by
  refine ⟨o.a.add r.u,o.b.add r.v,o.c.add r.s,o.d.add r.t,?_,?_⟩
  · exact (((((o.j.add (r.u.mul (o.j.mul o.H))).add (r.v.mul ((o.j.mul o.j).mul o.c))).add
        (r.s.mul ((o.j.mul o.j).mul o.b))).add (r.t.mul ((o.j.mul o.j).mul (o.X.add o.W)))).add
        ((r.u.mul r.t).mul ((((wt.num 2).mul o.j).mul o.H).mul o.H)))
  · exact ((((o.z.add (r.u.mul (wt.zero (a:=0)))).add (r.v.mul (wt.zero (a:=0)))).add (r.s.mul (wt.zero (a:=0)))).add
      (r.t.mul (o.z.mul o.z))).add ((r.u.mul r.t).mul (wt.zero (a:=0)))
end Quiet

structure Fresh (w : A → Nat) (p : Arm (Even A)) (l r : List A) : Prop where
  quad : Quadratic w 2 p
  high : 2 < charge w l
  extract : ∀ x, Even.read l (p.e*x) = Even.read r x

namespace Fresh
variable {l r : List A} (h : Fresh w p l r)
include h
theorem pack {q a b c d f : Even A} (x : wt w 0 q) (ha : wt w 0 a) (hb : wt w 0 b)
    (hc : wt w 0 c) (hd : wt w 0 d) :
    Even.read l (p.pack q a b c d f) = Even.read r f := by
  have lo := ((((x.inc (show 0≤2 by omega)).add (h.quad.u.mul ha)).add
    (h.quad.v.mul hb)).add (h.quad.s.mul hc)).add (h.quad.t.mul hd)
  rw [Arm.pack,Even.read_add,h.extract]
  have z : Even.read l (q+p.u*a+p.v*b+p.s*c+p.t*d)=0 := Order.vanish lo l h.high
  rw [z,Int.zero_add]
variable (o : Quiet w g)
include o
theorem B (k : Nat) :
    Even.read l ((g.grow p).B k) = ((k:Int)+1)*(k+2)*Even.read r (g.B (k+2)) := by
  rw [Seed.B_next,h.pack (o.B k) ((o.B k).mul (o.u k)) ((o.B k).mul (o.v k))
    ((o.B k).mul (o.s k)) ((o.B k).mul (o.t k))]
  rw [show g.B k*g.peak k = Seed.K k*g.B (k+2) by rw [Seed.peak,Seed.B_shift];grind,
    Even.read_K]

theorem D (k : Nat) :
    Even.read l ((g.grow p).D k) = ((k:Int)+1)*(k+2)*
      (Even.read r (g.D (k+2)) - 2*Even.read r (g.B (k+2))) := by
  rw [Seed.D_next,h.pack (o.D k) ((o.B k).mul ((o.yu k).add ((o.u k).mul (o.Y k))))
      ((o.B k).mul ((o.yv k).add ((o.v k).mul (o.Y k))))
      ((o.B k).mul ((o.ys k).add ((o.s k).mul (o.Y k))))
      ((o.B k).mul ((o.yt k).add ((o.t k).mul (o.Y k)))),
      Even.read_K,Even.read_sub,Even.read_two]

theorem T (k : Nat) :
    Even.read l ((g.grow p).T k) = ((k:Int)+1)*(k+2)*Even.read r (g.T (k+2)) +
      Even.read r (g.D k) := by
  rw [Seed.T_next,h.pack (o.T k) ((o.B k).mul (wt.one.add ((o.u k).mul o.M)))
      (((o.B k).mul (o.v k)).mul o.M) (((o.B k).mul (o.s k)).mul o.M)
      ((o.B k).mul (((wt.num 2).mul o.W).add ((o.t k).mul o.M))),
      Even.read_add,Even.read_K]
end Fresh
#print axioms Fresh.T
end StarWords
