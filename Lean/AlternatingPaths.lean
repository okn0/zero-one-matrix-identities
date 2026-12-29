import SignedRemoval
import MatrixProducts

/-! The sum of a test over all length-d walks with prescribed endpoints.
If the test changes sign on adjacent swaps, even blocks commute and the
trace of each positive even power vanishes. -/
namespace MatrixWords.AL

abbrev Steps (n : Nat) := List (Fin n × Fin n)
abbrev Test (n : Nat) := Steps n → Int

variable {n d : Nat} {A : Type} {i j s t : Fin n} {f g : Test n}
  {w : Steps n}

theorem tot_neg (l : List A) (p : A → Int) :
    total (fun a => -p a) l = -total p l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [total_cons,total_cons,ih]; omega

theorem tot_sub (l : List A) (p q : A → Int) :
    total (fun a => p a - q a) l = total p l - total q l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [total_cons,total_cons,total_cons,ih]; omega

def front (e : Fin n × Fin n) (f : Test n) : Test n := fun w => f (e::w)

def paths : Nat → Fin n → Fin n → Test n → Test n
  | 0, i, j, f => if i=j then f else fun _ => 0
  | d+1, i, j, f => fun w =>
    total (fun s => paths d s j (front (i,s) f) w) (List.finRange n)

@[simp] theorem paths_zero (d : Nat) (i j : Fin n) (w : Steps n) :
    paths d i j (fun _ => 0) w = 0 := by
  induction d generalizing i with
  | zero => rw [paths]; split <;> rfl
  | succ d ih =>
    rw [paths]
    exact tot_zero (fun s _ => ih s)

theorem paths_neg (d : Nat) (i j : Fin n) (f : Test n) (w : Steps n) :
    paths d i j (fun u => -f u) w = -paths d i j f w := by
  induction d generalizing i f with
  | zero => rw [paths,paths]; split <;> rfl
  | succ d ih =>
    rw [paths,paths,← tot_neg]
    exact tot_congr (fun s _ => ih s (front (i,s) f))

theorem paths_sub (d : Nat) (i j : Fin n) (f g : Test n) (w : Steps n) :
    paths d i j (fun u => f u - g u) w = paths d i j f w - paths d i j g w := by
  induction d generalizing i f g with
  | zero => rw [paths,paths,paths]; split <;> rfl
  | succ d ih =>
    rw [paths,paths,paths,← tot_sub]
    exact tot_congr (fun s _ => ih s (front (i,s) f) (front (i,s) g))

theorem paths_scale (d : Nat) (i j : Fin n) (k : Int) (f : Test n) (w : Steps n) :
    paths d i j (fun u => k*f u) w = k*paths d i j f w := by
  induction d generalizing i f with
  | zero => rw [paths,paths]; split <;> simp
  | succ d ih =>
    rw [paths,paths,← tot_scale]
    exact tot_congr (fun s _ => ih s (front (i,s) f))

theorem paths_total (d : Nat) (i j : Fin n) (l : List A) (F : A → Test n)
    (w : Steps n) :
    paths d i j (fun u => total (fun a => F a u) l) w =
      total (fun a => paths d i j (F a) w) l := by
  induction d generalizing i F with
  | zero =>
    simp only [paths]
    split
    · rfl
    · exact (tot_zero (fun _ _ => rfl)).symm
  | succ d ih =>
    simp only [paths]
    rw [tot_swap l]
    exact tot_congr (fun s _ => ih s (fun a => front (i,s) (F a)))

theorem paths_pick (d : Nat) (i j : Fin n) (l : List A) (F : A → List A → Test n)
    (w : Steps n) :
    paths d i j (fun u => pick l (fun a s => F a s u)) w =
      pick l (fun a s => paths d i j (F a s) w) := by
  induction l generalizing F with
  | nil => exact paths_zero _ _ _ _
  | cons a l ih =>
    simp only [pick]
    rw [paths_sub,ih (fun b s => F b (a::s))]

theorem paths_skew (h : Skew f) (d : Nat) (i j : Fin n) :
    Skew (paths d i j f) := by
  induction d generalizing i f with
  | zero =>
    rw [paths]; split
    · exact h
    · intro _ _ _ _; rfl
  | succ d ih =>
    intro u a b v
    simp only [paths,← tot_neg]
    exact tot_congr (fun s _ => ih (h.head (i,s)) s u a b v)

theorem paths_one (i j : Fin n) (f : Test n) :
    paths 1 i j f = front (i,j) f := by
  funext w
  simp only [paths]
  have hj : j ∈ List.finRange n := List.mem_finRange _
  rw [tot_single _ (indices _) hj]
  · rw [if_pos rfl]
  · intro a _ ne
    rw [if_neg ne]

theorem paths_comp (a b : Nat) (i j : Fin n) (f : Test n) (w : Steps n) :
    total (fun z => paths a z j (paths b i z f) w) (List.finRange n) =
      paths (b+a) i j f w := by
  induction b generalizing i f with
  | zero =>
    rw [Nat.zero_add,tot_single _ (indices _) (List.mem_finRange i)]
    · simp only [paths,if_true]
    · intro z _ ne
      simp only [paths,if_neg (Ne.symm ne),paths_zero]
  | succ b ih =>
    rw [Nat.succ_add]
    simp only [paths]
    have move (z : Fin n) := paths_total a z j (List.finRange n)
      (fun s => paths b s z (front (i,s) f)) w
    simp only [move]
    rw [tot_swap]
    exact tot_congr (fun s _ => ih _ _)

/-- Move one letter from one side of a path to the other. -/
theorem cross (h : Skew f) (x : Fin n × Fin n) (d : Nat) (i j : Fin n) :
    front x (paths d i j f) = fun w => (-1:Int)^d*paths d i j (front x f) w := by
  induction d generalizing f i with
  | zero =>
    rw [paths,paths]
    funext u
    split <;> simp [front]
  | succ d ih =>
    funext u
    change paths (d+1) i j f (x::u) = _
    rw [paths,paths,← tot_scale]
    apply tot_congr
    intro s _
    have eq := congrFun (ih (h.head (i,s)) s) u
    have flip : front x (front (i,s) f) = fun w => -front (i,s) (front x f) w :=
      funext (fun w => h [] (i,s) x w)
    change paths d s j (front (i,s) f) (x::u) =
      (-1:Int)^d * paths d s j (front x (front (i,s) f)) u at eq
    rw [eq,flip,paths_neg,Int.pow_succ]
    grind

theorem cross_even (h : Skew f) (x : Fin n × Fin n) (d : Nat) (i j : Fin n) :
    front x (paths (2*d) i j f) = paths (2*d) i j (front x f) := by
  rw [cross h,Int.pow_mul]
  simp [Int.one_pow]

theorem paths_comm (h : Skew f) (a b : Nat) (i j s t : Fin n) (w : Steps n) :
    paths a i j (paths (2*b) s t f) w = paths (2*b) s t (paths a i j f) w := by
  induction a generalizing f i with
  | zero => simp only [paths]; split <;> simp [paths_zero]
  | succ a ih =>
    simp only [paths,cross_even h]
    rw [paths_total _ _ _ _ (fun v => paths a v j (front (i,v) f))]
    exact tot_congr (fun v _ => ih (h.head (i,v)) _)

theorem cross_odd (h : Skew f) (x : Fin n × Fin n) (d : Nat) (i j : Fin n)
    (w : Steps n) :
    paths (2*d+1) i j (front x f) w = -paths 1 x.1 x.2 (paths (2*d+1) i j f) w := by
  rw [paths_one,Prod.eta,cross h,Int.pow_succ,Int.pow_mul]
  simp [Int.one_pow]

theorem trace_even (h : Skew f) (pos : 0 < d) (w : Steps n) :
    total (fun i => paths (2*d) i i f w) (List.finRange n) = 0 := by
  cases d with
  | zero => contradiction
  | succ d =>
    let V := List.finRange n
    have zero : total (fun i => paths (2*(d+1)) i i f w) V =
        -total (fun i => paths (2*(d+1)) i i f w) V := by
      rw [show 2*(d+1)=2*d+1+1 by omega]
      calc
        _ = total (fun i => total (fun j => paths (2*d+1) j i (front (i,j) f) w) V) V := rfl
        _ = total (fun j => total (fun i => paths (2*d+1) j i (front (i,j) f) w) V) V :=
             tot_swap _ _ _
        _ = _ := by
          rw [← tot_neg]
          apply tot_congr
          intro j _
          rw [← paths_comp 1 (2*d+1) j j f w,← tot_neg]
          exact tot_congr (fun i _ => cross_odd h (i,j) d j i w)
    change total _ V = 0
    omega

#print axioms paths_comm
#print axioms trace_even
end MatrixWords.AL
