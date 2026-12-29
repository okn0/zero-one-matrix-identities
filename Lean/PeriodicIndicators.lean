import SparseSums

/-!
An integer selector from small periods. For each subset of {1,...,n},
use period H plus its size and phase m plus its sum, with the parity
of the size supplying the sign. If r ≤ m < (n+1)H the answer is
exactly the indicator of r=m. No assumption on the characteristic is
needed. The positive quotients cancel by toggling one subset member.
-/
namespace MatrixWords.Binary

variable {n k m r H j u d v : Nat}

def alt : Nat → (Nat → Nat → Int) → Int
 | 0, f => f 0 0
 | n+1, f => alt n f - alt n (fun j u => f (j+1) (u+(n+1)))

theorem alt_congr {f g : Nat → Nat → Int}
    (h : ∀ j ≤ n, ∀ u ≤ j*n, f j u = g j u) : alt n f = alt n g := by
  induction n generalizing f g with
  | zero => exact h 0 (by omega) 0 (by omega)
  | succ n ih =>
    rw [alt,alt]
    congr 1
    · exact ih (fun j hj u hu => h j (by omega) u (by rw [Nat.mul_succ]; omega))
    · exact ih (fun j hj u hu => h (j+1) (by omega) _
        (by rw [Nat.succ_mul,Nat.mul_succ]; omega))

theorem alt_zero (n : Nat) : alt n (fun _ _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [alt,ih]; omega

theorem toggle {f : Nat → Nat → Int} (pos : 1 ≤ k) (le : k ≤ n)
    (stable : ∀ j u, f (j+1) (u+k) = f j u) : alt n f = 0 := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    rw [alt]
    by_cases eq : k = n+1
    · subst k
      simp [stable]
    · have lhs := ih (by omega) stable
      have rhs := ih (f:=fun j u => f (j+1) (u+(n+1))) (by omega) (by
        intro j u
        rw [show u+k+(n+1)=u+(n+1)+k by omega,stable])
      omega

def term (H m r k j u : Nat) : Int :=
  if r+(H+j)*k = m+u then 1 else 0

theorem kill (H m r : Nat) (pos : 1 ≤ k) (le : k ≤ n) :
    alt n (term H m r k) = 0 := by
  apply toggle pos le
  intro j u
  simp only [term,← Nat.add_assoc,Nat.succ_mul]
  split <;> split <;> omega

theorem origin (H n : Nat) (le : r ≤ m) :
    alt n (term H m r 0) = if r=m then 1 else 0 := by
  induction n with
  | zero => simp [alt,term]
  | succ n ih =>
    rw [alt,ih]
    have vanish : alt n (fun j u => term H m r 0 (j+1) (u+(n+1))) = 0 := by
      refine Eq.trans (alt_congr ?_) (alt_zero n)
      intro j _ u _
      simp only [term,Nat.mul_zero,Nat.add_zero]
      rw [if_neg (by omega)]
    rw [vanish,Int.sub_zero]

def pulse (d v r : Nat) : Int := if r%d = v%d then 1 else 0

theorem multiple (pos : 0 < d) (le : r ≤ v) (lt : v < d*(n+1)) :
    pulse d v r =
      total (fun k => if r+d*k = v then (1:Int) else 0) (List.range (n+1)) := by
  unfold pulse
  split
  next eq =>
    have vr := Nat.div_add_mod v d
    have rr := Nat.div_add_mod r d
    rw [eq] at rr
    let k := v/d - r/d
    have e : r+d*k=v := by
      have b : r/d ≤ v/d := Nat.div_le_div_right le
      have f : r/d + k = v/d := by unfold k; omega
      have := congrArg (d*·) f
      rw [Nat.mul_add] at this
      omega
    have hk : k < n+1 := Nat.lt_of_mul_lt_mul_left (by omega : d*k < d*(n+1))
    rw [tot_single _ List.nodup_range (List.mem_range.mpr hk),if_pos e]
    intro b _ ne
    exact if_neg (fun h => ne (Nat.eq_of_mul_eq_mul_left pos (by omega)))
  next ne =>
    symm
    apply tot_zero
    intro k _
    apply if_neg
    intro eq
    exact ne (by rw [← eq,Nat.add_mul_mod_self_left])

theorem alt_total (n : Nat) (l : List Nat) (f : Nat → Nat → Nat → Int) :
    alt n (fun j u => total (fun k => f k j u) l) =
    total (fun k => alt n (f k)) l := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [alt,ih,ih (fun k j u => f k (j+1) (u+(n+1)))]
    clear ih
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [total_cons,alt] at ih ⊢
      omega

def comb (H n m r : Nat) : Int :=
  alt n (fun j u => pulse (H+j) (m+u) r)

/-- The integer sum of periodic indicators is supported at m on
the entire interval 0,...,m. -/
theorem comb_exact (width : m < H*(n+1)) (le : r ≤ m) :
    comb H n m r = if r=m then 1 else 0 := by
  unfold comb
  have pos : 0 < H := by
    by_cases h : H=0
    · simp [h] at width
    · omega
  have e : alt n (fun j u => pulse (H+j) (m+u) r) =
      alt n (fun j u => total (fun k => term H m r k j u) (List.range (n+1))) := by
    apply alt_congr
    intro j _ u hu
    exact multiple (by omega) (by omega) (by rw [Nat.add_mul,Nat.mul_succ j]; omega)
  rw [e,alt_total n _ (term H m r),tot_single _ List.nodup_range
    (List.mem_range.mpr (Nat.zero_lt_succ n)),origin H n le]
  intro k hk ne
  have := List.mem_range.mp hk
  exact kill _ _ _ (by omega) (by omega)

#print axioms toggle
#print axioms comb_exact
end MatrixWords.Binary
