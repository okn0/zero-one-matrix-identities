import FourContractions

/-! Computation of the coefficient of the four new generators.
Each step sends the three families B, D and T back to their span. -/
namespace StarWords.Seed
open Lean.Grind
variable {R : Type} [CommRing R]
attribute [local instance] Semiring.natCast
variable (g : Seed R) (p : Arm R) (k : Nat)
def B := g.j * g.H^k
def N := g.X+g.W+2*g.W*g.W
def Y := (k+1:R)*g.N*g.j - k*g.z
def D := g.B k * g.Y k
def M := g.a - g.W*g.W
def T := g.B k * g.M

def K (k : Nat) : R := (k+1:R)*(k+2:R)
def u := (k+1:R)*g.H
def v := (k+1:R)*g.j*g.c
def s := (k+1:R)*g.j*g.b
def t := (k+1:R)*g.j*(g.X+g.W)-k*g.z
def peak := K k*g.H*g.H

theorem B_succ : g.B (k+1) = g.B k*g.H := by
  rw [B,B,Semiring.pow_succ,Semiring.mul_assoc]
theorem B_shift : g.B (k+2) = g.B k*g.H*g.H := by rw [B_succ,B_succ]

theorem H_next : (g.grow p).H =
    p.pack g.H (g.H*g.H) (g.H*g.j*g.c) (g.H*g.j*g.b)
      (g.H*g.j*(g.X+g.W)-g.j) (2*g.H*g.H*g.H-g.j*g.H) := by
  have w : (g.grow p).W = p.pack g.W 0 0 0 (-1) 0 := by
    unfold W grow Arm.pack
    dsimp only;grind
  rw [H,w,show (g.grow p).j=g.nextJ p from rfl,nextJ,Arm.pack_mul]
  unfold H;apply Arm.pack_same <;> grind

theorem B_next : (g.grow p).B k =
    p.pack (g.B k) (g.B k*g.u k) (g.B k*g.v k) (g.B k*g.s k)
      (g.B k*g.t k) (g.B k*g.peak k) := by
  induction k with
  | zero =>
    simp only [B,Semiring.pow_zero,Semiring.mul_one,show (g.grow p).j=g.nextJ p from rfl]
    unfold nextJ u v s t peak K
    rw [Semiring.natCast_zero]
    apply Arm.pack_same <;> grind
  | succ k ih =>
    rw [B_succ,ih,H_next,Arm.pack_mul,B_succ]
    unfold u v s t peak K H
    rw [Semiring.natCast_succ]
    have wz := g.wz
    have pj : (g.X*g.W-g.b*g.c)*g.j=1 := g.pinv
    apply Arm.pack_same <;> grind

def yu := (k+1:R)*(g.N*g.j*g.H-g.j)
def yv := (k+1:R)*g.N*g.j*g.j*g.c
def ys := (k+1:R)*g.N*g.j*g.j*g.b
def yt := (k+1:R)*(g.N*g.j*g.j*(g.X+g.W)-(2+4*g.W)*g.j)-k*g.z*g.z
def ypeak := (k+1:R)*(2*g.N*g.j*g.H*g.H-g.j*g.j*(g.X+g.W)-(2+4*g.W)*g.j*g.H)

theorem Y_next : (g.grow p).Y k =
    p.pack (g.Y k) (g.yu k) (g.yv k) (g.ys k) (g.yt k) (g.ypeak k) := by
  have n : (g.grow p).N = p.pack g.N (-1) 0 0 (-(2+4*g.W)) 0 := by
    have tt := p.tt
    unfold N X W grow Arm.pack
    dsimp only;grind
  rw [Y,n,show (g.grow p).j=g.nextJ p from rfl,show (g.grow p).z=g.nextZ p from rfl,
      nextJ,nextZ,Semiring.mul_assoc,Arm.pack_mul,Arm.pack_scale,Arm.pack_scale,Arm.pack_sub]
  unfold yu yv ys yt ypeak Y;apply Arm.pack_same <;> grind

theorem D_next : (g.grow p).D k =
    p.pack (g.D k)
      (g.B k*(g.yu k + g.u k*g.Y k)) (g.B k*(g.yv k + g.v k*g.Y k))
      (g.B k*(g.ys k + g.s k*g.Y k)) (g.B k*(g.yt k + g.t k*g.Y k))
      (K k*(g.D (k+2) - 2*g.B (k+2))) := by
  rw [D,B_next,Y_next,Arm.pack_mul,D,D,B_shift]
  apply Arm.pack_same
  all_goals try grind
  unfold yu yv ys yt ypeak u v s t Y peak K N H
  rw [Semiring.natCast_add]
  have wz := g.wz
  have pj : (g.X*g.W-g.b*g.c)*g.j=1 := g.pinv
  grind

theorem T_next : (g.grow p).T k =
    p.pack (g.T k)
      (g.B k*(1+g.u k*g.M)) (g.B k*g.v k*g.M)
      (g.B k*g.s k*g.M) (g.B k*(2*g.W+g.t k*g.M))
      (K k*g.T (k+2)+g.D k) := by
  have m : (g.grow p).M = p.pack g.M 1 0 0 (2*g.W) 0 := by
    have tt := p.tt
    unfold M W grow Arm.pack
    dsimp only;grind
  rw [T,B_next,m,Arm.pack_mul,T,T,B_shift,D]
  apply Arm.pack_same
  all_goals try grind
  unfold u t Y peak K N H
  grind
#print axioms B_next
#print axioms D_next
#print axioms T_next
end StarWords.Seed
