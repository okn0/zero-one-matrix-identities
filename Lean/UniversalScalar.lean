import ScalarOnIntegers

/-! Passing from integer evaluations to all commutative rings by coefficient
interpolation. Scalarity is tested by zero off the diagonal and equality
to one fixed diagonal entry on it. -/
namespace CentralWords
open MatrixWords Lean.Grind
attribute [local instance] Ring.intCast
variable {K A : Type} [CommRing K] {n : Nat}

def valOver (y : A → K) (P : Sparse A Int) : K :=
  total (fun s => (Int.cast s.2 : K) * mon y s.1) P

theorem has_bound (P : Sparse A Int) : ∃ d, DegreeAtMost d P := by
  induction P with
  | nil => exact ⟨0,fun _ h => by contradiction⟩
  | cons v P ih =>
    obtain ⟨d,h⟩ := ih
    refine ⟨v.1.length+d,?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · omega
    · have := h t ht; omega

theorem int_coeff0 [DecidableEq A] (P : Sparse A Int)
    (zero : ∀ x : A → Int, valOver x P = 0) (t : List A) : coeff t P = 0 := by
  obtain ⟨d,h⟩ := has_bound P
  let S := (List.range (d+1)).map Int.ofNat
  have nd : S.Nodup := nodup_apply List.nodup_range (fun _ _ => Int.ofNat_inj.mp)
  apply scalar_coeff (show d < S.length by simp [S]) nd h.each
  intro x
  simpa only [valOver,value,Int.cast_id] using zero x

theorem transfer_zero [DecidableEq A] (P : Sparse A Int)
    (zero : ∀ x : A → Int, valOver x P = 0) (y : A → K) :
    valOver y P = 0 := by
  let Q := P.map (fun s => (s.1,(Int.cast s.2 : K)))
  have e : valOver y P = value y Q := by rw [value]; unfold Q; rw [tot_map]; rfl
  rw [e]
  apply vanish_formal
  intro t
  have h := congrArg (fun z : Int => (Int.cast z : K)) (int_coeff0 P zero t)
  unfold Q coeff
  rw [tot_map]
  simp only [coeff,Binary.cast_total,Ring.intCast_zero] at h
  refine Eq.trans ?_ h
  apply tot_congr
  intro s _
  by_cases hp : s.1.Perm t <;> simp [hp,Ring.intCast_zero]

def opp (P : Sparse A Int) := P.map (fun s => (s.1,-s.2))

theorem eval_diff (y : A → K) (P Q : Sparse A Int) :
    valOver y (P ++ opp Q) = valOver y P - valOver y Q := by
  rw [valOver,tot_append,Ring.sub_eq_add_neg]
  congr 1
  induction Q with
  | nil => simp only [opp,List.map_nil,valOver,total_nil]; grind
  | cons s Q ih =>
    rw [show opp (s::Q) = (s.1,-s.2)::opp Q from rfl,total_cons,ih]
    simp only [valOver, total_cons,Ring.intCast_neg,Ring.neg_mul]
    grind

theorem transfer_eq [DecidableEq A] (P Q : Sparse A Int)
    (eq : ∀ x : A → Int, valOver x P = valOver x Q) (y : A → K) :
    valOver y P = valOver y Q := by
  have h : ∀ x : A → Int, valOver x (P ++ opp Q) = 0 := by
    intro x
    rw [eval_diff,eq,Int.sub_self]
  have H := transfer_zero _ h y
  rw [eval_diff] at H
  grind

theorem word_binary (l : List Slot) : ∀ s ∈ toWord l, s = 0 ∨ s = 1 := by
  intro s h
  simp only [toWord,word5,List.mem_append,List.mem_replicate,List.mem_cons] at h
  grind

theorem pair_asFamily (x : Edge (Fin n) → K) (l : List Slot) :
    matrixWord (asFamily x) (toWord l) =
      matrixWord (pair (asFamily x 0) (asFamily x 1)) (toWord l) := by
  suffices ∀ w : Word, (∀ s ∈ w, s = 0 ∨ s = 1) →
      matrixWord (asFamily x) w =
      matrixWord (pair (asFamily x 0) (asFamily x 1)) w from this _ (word_binary l)
  intro w
  induction w with
  | nil => intro; rfl
  | cons a w ih =>
    intro h
    rw [matrixWord,matrixWord,ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]
    rcases h a List.mem_cons_self with rfl|rfl <;> rfl

def observation (L : List Term) (i j : Fin n) : Sparse (Edge (Fin n)) Int :=
  L.flatMap fun t => (expand i j (toWord t.1)).map (fun es => (es,t.2))

theorem observation_value (x : Edge (Fin n) → K) (L : List Term) (i j : Fin n) :
    valOver x (observation L i j) = evalTerms L (asFamily x 0) (asFamily x 1) i j := by
  unfold valOver observation evalTerms
  rw [tot_join]
  apply tot_congr
  intro t _
  rw [tot_map]
  simp only [tot_scale,word_expansion,pair_asFamily]

theorem scalar_transfer (L : List Term) (p : Fin n)
    (ok : ∀ X Y : ZM n, Scalar (evalTerms L X Y))
    (X Y : Mat n K) (i j : Fin n) :
    evalTerms L X Y i j = if i = j then evalTerms L X Y p p else 0 := by
  let x : Edge (Fin n) → K := fun e => pair X Y e.sym e.src e.dst
  change evalTerms L (asFamily x 0) (asFamily x 1) i j =
    if i = j then evalTerms L (asFamily x 0) (asFamily x 1) p p else 0
  rw [← observation_value,← observation_value]
  split
  · rename_i h
    apply transfer_eq
    intro y
    obtain ⟨c,hc⟩ := ok (asFamily y 0) (asFamily y 1)
    rw [observation_value,observation_value,hc]
    simp [scalar,diag,h]
  · rename_i h
    apply transfer_zero
    intro y
    obtain ⟨c,hc⟩ := ok (asFamily y 0) (asFamily y 1)
    rw [observation_value,hc]
    simp [scalar,diag,h]

theorem scalar_ring (X Y : Mat 4 K) :
    ∃ c : K, ∀ i j, nine.matrix X Y i j = if i = j then c else 0 :=
  ⟨nine.matrix X Y 0 0, scalar_transfer nine.terms 0 scalar_integer X Y⟩

#print axioms scalar_ring
end CentralWords
