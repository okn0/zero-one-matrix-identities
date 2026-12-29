import CentralConstruction

/-! Four quadratic elements contributed by a single arm of the star.
All calculations in this file take place in a commutative ring. -/
namespace StarWords
open Lean.Grind
variable {R : Type} [CommRing R]

structure Arm (R : Type) [CommRing R] where
  u : R
  v : R
  s : R
  t : R
  uu : u*u=0
  uv : u*v=0
  us : u*s=0
  vv : v*v=0
  vs : v*s= -(u*t)
  vt : v*t=0
  ss : s*s=0
  st : s*t=0
  tt : t*t=0

namespace Arm
variable (p : Arm R)
def e := p.u*p.t
def pack (q a b c d h : R) := q + p.u*a + p.v*b + p.s*c + p.t*d + p.e*h

theorem pack_add (q a b c d h r i j k l f : R) :
    p.pack q a b c d h + p.pack r i j k l f =
      p.pack (q+r) (a+i) (b+j) (c+k) (d+l) (h+f) := by
  unfold pack;grind
theorem pack_sub (q a b c d h r i j k l f : R) :
    p.pack q a b c d h - p.pack r i j k l f =
      p.pack (q-r) (a-i) (b-j) (c-k) (d-l) (h-f) := by
  unfold pack;grind
theorem pack_scale (q a b c d h r : R) :
    r*p.pack q a b c d h = p.pack (r*q) (r*a) (r*b) (r*c) (r*d) (r*h) := by
  unfold pack;grind
theorem pack_mul (q a b c d h r i j k l f : R) :
    p.pack q a b c d h * p.pack r i j k l f =
      p.pack (q*r) (q*i+a*r) (q*j+b*r) (q*k+c*r) (q*l+d*r)
        (q*f+h*r+a*l+d*i-b*k-c*j) := by
  have uu := p.uu
  have uv := p.uv
  have us := p.us
  have vv := p.vv
  have vs := p.vs
  have vt := p.vt
  have ss := p.ss
  have st := p.st
  have tt := p.tt
  unfold pack e;grind

theorem pack_one : p.pack 1 0 0 0 0 0=1 := by unfold pack;grind
theorem pack_same {q a b c d h r i j k l f : R}
    (h0 : q=r) (h1 : a=i) (h2 : b=j) (h3 : c=k) (h4 : d=l) (h5 : h=f) :
    p.pack q a b c d h = p.pack r i j k l f := by rw [h0,h1,h2,h3,h4,h5]
end Arm

structure Seed (R : Type) [CommRing R] where
  a : R
  b : R
  c : R
  d : R
  j : R
  z : R
  zj : (1-d)*z=1
  pj : ((1-d-a)*(1-d)-b*c)*j=1

namespace Seed

def origin (R : Type) [CommRing R] : Seed R :=
  ⟨0,0,0,0,1,1,by grind,by grind⟩
variable (g : Seed R) (p : Arm R)
def W := 1-g.d
def X := g.W-g.a
def P := g.X*g.W-g.b*g.c
def H := g.W*g.j
theorem wz : g.W*g.z=1 := g.zj
theorem pinv : g.P*g.j=1 := g.pj

def nextZ := p.pack g.z 0 0 0 (g.z*g.z) 0
def nextJ := p.pack g.j (g.j*g.H) (g.j*g.j*g.c) (g.j*g.j*g.b) (g.j*g.j*(g.X+g.W))
                         (2*g.j*g.H*g.H)

theorem nextP :
    ((1-(g.d+p.t)-(g.a+p.u))*(1-(g.d+p.t))-(g.b+p.v)*(g.c+p.s)) =
      p.pack g.P (-g.W) (-g.c) (-g.b) (-(g.X+g.W)) 2 := by
  have vs := p.vs
  have tt := p.tt
  unfold Arm.pack Arm.e P X W;grind

theorem next_inv :
    ((1-(g.d+p.t)-(g.a+p.u))*(1-(g.d+p.t))-(g.b+p.v)*(g.c+p.s))*g.nextJ p=1 := by
  rw [nextP,nextJ,Arm.pack_mul,← p.pack_one]
  have pi := g.pinv
  have eq : g.X*g.W - g.b*g.c=g.P := rfl
  unfold H
  apply Arm.pack_same <;> grind

def grow : Seed R where
  a := g.a+p.u
  b := g.b+p.v
  c := g.c+p.s
  d := g.d+p.t
  z := g.nextZ p
  j := g.nextJ p
  zj := by
    have wz := g.zj
    have tt := p.tt
    unfold nextZ Arm.pack;grind
  pj := g.next_inv p

end Seed
#print axioms Seed.grow
end StarWords
