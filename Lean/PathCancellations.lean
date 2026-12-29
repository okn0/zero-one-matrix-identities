import DiagonalWalks

/-! All cancellations use four labels. Replacing reversed differences
by their negatives keeps the polynomial checks small. -/
namespace CentralWords
set_option linter.unusedSimpArgs false

theorem cancel1 (a b c d : Int) :
    P a a b c d a + P a b c d a a = 0 := by
  simp only [P,Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add,Int.sub_zero,Int.zero_sub]
  try simp only [show b-a = -(a-b) by omega,
    show c-a = -(a-c) by omega,
    show d-a = -(a-d) by omega,
    show c-b = -(b-c) by omega,
    show d-b = -(b-d) by omega,
    show d-c = -(c-d) by omega]
  generalize a-b = xab, a-c = xac, a-d = xad, b-c = xbc, b-d = xbd, c-d = xcd
  grind (splits := 0)

theorem cancel2 (a b c d : Int) :
    P a b a c b d + P a c b a b d = 0 := by
  simp only [P,Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add,Int.sub_zero,Int.zero_sub]
  try simp only [show b-a = -(a-b) by omega,
    show c-a = -(a-c) by omega,
    show d-a = -(a-d) by omega,
    show c-b = -(b-c) by omega,
    show d-b = -(b-d) by omega,
    show d-c = -(c-d) by omega]
  rw [show b-c+(a-b)=a-c by omega]
  generalize a-b = xab, a-c = xac, a-d = xad, b-c = xbc, b-d = xbd, c-d = xcd
  grind (splits := 0)

theorem cancel3 (a b c d : Int) :
    P a b a c d b + P a c d b a b = 0 := by
  simp only [P,Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add,Int.sub_zero,Int.zero_sub]
  try simp only [show b-a = -(a-b) by omega,
    show c-a = -(a-c) by omega,
    show d-a = -(a-d) by omega,
    show c-b = -(b-c) by omega,
    show d-b = -(b-d) by omega,
    show d-c = -(c-d) by omega]
  generalize a-b = xab, a-c = xac, a-d = xad, b-c = xbc, b-d = xbd, c-d = xcd
  grind (splits := 0)

theorem cancel4 (a b c d : Int) :
    P a b c a d b + P a d b c a b = 0 := by
  simp only [P,Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add,Int.sub_zero,Int.zero_sub]
  try simp only [show b-a = -(a-b) by omega,
    show c-a = -(a-c) by omega,
    show d-a = -(a-d) by omega,
    show c-b = -(b-c) by omega,
    show d-b = -(b-d) by omega,
    show d-c = -(c-d) by omega]
  generalize a-b = xab, a-c = xac, a-d = xad, b-c = xbc, b-d = xbd, c-d = xcd
  grind (splits := 0)

theorem cancel5 (a b c d : Int) :
    P a b c a d c + P a d c a b c = 0 := by
  simp only [P,Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add,Int.sub_zero,Int.zero_sub]
  try simp only [show b-a = -(a-b) by omega,
    show c-a = -(a-c) by omega,
    show d-a = -(a-d) by omega,
    show c-b = -(b-c) by omega,
    show d-b = -(b-d) by omega,
    show d-c = -(c-d) by omega]
  generalize a-b = xab, a-c = xac, a-d = xad, b-c = xbc, b-d = xbd, c-d = xcd
  grind (splits := 0)

theorem cancel6 (a b c d : Int) :
    P a b c b d c + P a b d c b c = 0 := by
  simp only [P,Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add,Int.sub_zero,Int.zero_sub]
  try simp only [show b-a = -(a-b) by omega,
    show c-a = -(a-c) by omega,
    show d-a = -(a-d) by omega,
    show c-b = -(b-c) by omega,
    show d-b = -(b-d) by omega,
    show d-c = -(c-d) by omega]
  rw [show b-c+ -(b-d) = -(c-d) by omega]
  generalize a-b = xab, a-c = xac, a-d = xad, b-c = xbc, b-d = xbd, c-d = xcd
  grind (splits := 0)


def common (a b c d : Int) :=
    (a-b)^2 * (a-c)^2 * (a-d)^2 * (b-c) * (b-d) * (c-d)^2

theorem surviving1 (a b c d : Int) :
    P a b a c d a + P a c d a b a = common a b c d := by
  simp only [P,common,Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add,Int.sub_zero,Int.zero_sub]
  try simp only [show b-a = -(a-b) by omega,
    show c-a = -(a-c) by omega,
    show d-a = -(a-d) by omega,
    show c-b = -(b-c) by omega,
    show d-b = -(b-d) by omega,
    show d-c = -(c-d) by omega]
  rw [show a-d=(a-c)+(c-d) by omega]
  generalize a-b = xab, a-c = xac, a-d = xad, b-c = xbc, b-d = xbd, c-d = xcd
  grind (splits := 0)

theorem surviving2 (a b c d : Int) :
    P b a c d a b = common a b c d := by
  simp only [P,common,Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add,Int.sub_zero,Int.zero_sub]
  try simp only [show b-a = -(a-b) by omega,
    show c-a = -(a-c) by omega,
    show d-a = -(a-d) by omega,
    show c-b = -(b-c) by omega,
    show d-b = -(b-d) by omega,
    show d-c = -(c-d) by omega]
  rw [show a-d=(a-b)+(b-d) by omega, show c-d=(b-d)-(b-c) by omega,
    show a-c=(a-b)+(b-c) by omega]
  generalize a-b = xab, a-c = xac, a-d = xad, b-c = xbc, b-d = xbd, c-d = xcd
  grind (splits := 0)

theorem surviving3 (a b c d : Int) :
    P c d a b a c = common a b c d := by
  simp only [P,common,Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add,Int.sub_zero,Int.zero_sub]
  try simp only [show b-a = -(a-b) by omega,
    show c-a = -(a-c) by omega,
    show d-a = -(a-d) by omega,
    show c-b = -(b-c) by omega,
    show d-b = -(b-d) by omega,
    show d-c = -(c-d) by omega]
  rw [show a-d=(a-b)+(b-d) by omega, show c-d=(b-d)-(b-c) by omega,
    show a-c=(a-b)+(b-c) by omega]
  generalize a-b = xab, a-c = xac, a-d = xad, b-c = xbc, b-d = xbd, c-d = xcd
  grind (splits := 0)

theorem surviving4 (a b c d : Int) :
    P d a b a c d = common a b c d := by
  simp only [P,common,Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add,Int.sub_zero,Int.zero_sub]
  try simp only [show b-a = -(a-b) by omega,
    show c-a = -(a-c) by omega,
    show d-a = -(a-d) by omega,
    show c-b = -(b-c) by omega,
    show d-b = -(b-d) by omega,
    show d-c = -(c-d) by omega]
  rw [show a-d=(a-b)+(b-d) by omega, show c-d=(b-d)-(b-c) by omega,
    show a-c=(a-b)+(b-c) by omega]
  generalize a-b = xab, a-c = xac, a-d = xad, b-c = xbc, b-d = xbd, c-d = xcd
  grind (splits := 0)

theorem adjacent1 (u a c d v : Int) :
    P u a a c d v = 0 := by
  simp only [P,Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add,Int.sub_zero,Int.zero_sub]
  try simp only [show a-u = -(u-a) by omega,
    show c-u = -(u-c) by omega,
    show d-u = -(u-d) by omega,
    show v-u = -(u-v) by omega,
    show c-a = -(a-c) by omega,
    show d-a = -(a-d) by omega,
    show v-a = -(a-v) by omega,
    show d-c = -(c-d) by omega,
    show v-c = -(c-v) by omega,
    show v-d = -(d-v) by omega]
  generalize u-a = xua, u-c = xuc, u-d = xud, u-v = xuv, a-c = xac, a-d = xad, a-v = xav, c-d = xcd, c-v = xcv, d-v = xdv
  grind (splits := 0)

theorem adjacent2 (u a b d v : Int) :
    P u a b b d v = 0 := by
  simp only [P,Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add,Int.sub_zero,Int.zero_sub]
  try simp only [show a-u = -(u-a) by omega,
    show b-u = -(u-b) by omega,
    show d-u = -(u-d) by omega,
    show v-u = -(u-v) by omega,
    show b-a = -(a-b) by omega,
    show d-a = -(a-d) by omega,
    show v-a = -(a-v) by omega,
    show d-b = -(b-d) by omega,
    show v-b = -(b-v) by omega,
    show v-d = -(d-v) by omega]
  rw [show a-d=(a-b)+(b-d) by omega]
  generalize u-a = xua, u-b = xub, u-d = xud, u-v = xuv, a-b = xab, a-d = xad, a-v = xav, b-d = xbd, b-v = xbv, d-v = xdv
  grind (splits := 0)

theorem adjacent3 (u a b c v : Int) :
    P u a b c c v = 0 := by
  simp only [P,Int.sub_self,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add,Int.sub_zero,Int.zero_sub]
  try simp only [show a-u = -(u-a) by omega,
    show b-u = -(u-b) by omega,
    show c-u = -(u-c) by omega,
    show v-u = -(u-v) by omega,
    show b-a = -(a-b) by omega,
    show c-a = -(a-c) by omega,
    show v-a = -(a-v) by omega,
    show c-b = -(b-c) by omega,
    show v-b = -(b-v) by omega,
    show v-c = -(c-v) by omega]
  generalize u-a = xua, u-b = xub, u-c = xuc, u-v = xuv, a-b = xab, a-c = xac, a-v = xav, b-c = xbc, b-v = xbv, c-v = xcv
  grind (splits := 0)

end CentralWords
