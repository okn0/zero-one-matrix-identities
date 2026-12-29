import PathSupport

/-! A partition into cancelling pairs and the two cycles meeting at one
vertex. All equality tests on finite vertex sets are reduced in the kernel. -/
namespace CentralWords
open MatrixWords

def matchesEnds (i j : Label) : Path → Bool
  | (u,_,_,_,_,v) => (u == i) && (v == j)

def pick (i j u v : Label) : Int := if u = i ∧ v = j then 1 else 0

structure Naming where
  a : Label
  b : Label
  c : Label
  d : Label
deriving DecidableEq

def labellings : List Naming := [
  ⟨0,1,2,3⟩, ⟨0,1,3,2⟩, ⟨0,2,1,3⟩, ⟨0,2,3,1⟩,
  ⟨0,3,1,2⟩, ⟨0,3,2,1⟩, ⟨1,0,2,3⟩, ⟨1,0,3,2⟩,
  ⟨1,2,0,3⟩, ⟨1,2,3,0⟩, ⟨1,3,0,2⟩, ⟨1,3,2,0⟩,
  ⟨2,0,1,3⟩, ⟨2,0,3,1⟩, ⟨2,1,0,3⟩, ⟨2,1,3,0⟩,
  ⟨2,3,0,1⟩, ⟨2,3,1,0⟩, ⟨3,0,1,2⟩, ⟨3,0,2,1⟩,
  ⟨3,1,0,2⟩, ⟨3,1,2,0⟩, ⟨3,2,0,1⟩, ⟨3,2,1,0⟩]

def cardRule (t : Naming) (i j : Label) :=
  pick i j t.a t.a + pick i j t.b t.b + pick i j t.c t.c + pick i j t.d t.d =
    if i = j then 1 else 0

theorem labellings_ok (t : Naming) (ht : t ∈ labellings) (i j : Label) :
    cardRule t i j := by
  have h : ∀ t ∈ labellings, ∀ i j : Label,
      pick i j t.a t.a + pick i j t.b t.b + pick i j t.c t.c + pick i j t.d t.d =
        if i = j then 1 else 0 := by decide +kernel
  exact h t ht i j

def pattern (a b c d : Label) : List Path :=
  [(a,a,b,c,d,a),(a,b,c,d,a,a)] ++
  [(a,b,a,c,b,d),(a,c,b,a,b,d)] ++
  [(a,b,a,c,d,b),(a,c,d,b,a,b)] ++
  [(a,b,c,a,d,b),(a,d,b,c,a,b)] ++
  (if b < d then [(a,b,c,a,d,c),(a,d,c,a,b,c)] else []) ++
  [(a,b,c,b,d,c),(a,b,d,c,b,c)] ++
  [(a,b,a,c,d,a),(a,c,d,a,b,a),(b,a,c,d,a,b),(c,d,a,b,a,c),(d,a,b,a,c,d)]

def bundle (t : Naming) := pattern t.a t.b t.c t.d

def selected (i j : Label) := (paths i j).filter live
def catalog (i j : Label) := (labellings.flatMap bundle).filter (matchesEnds i j)

set_option maxHeartbeats 3000000 in
theorem classified : ∀ i j : Label, (selected i j).Perm (catalog i j) := by
  have h : ∀ i j : Label, (selected i j).isPerm (catalog i j) = true := by
    decide +kernel
  exact fun i j => List.isPerm_iff.mp (h i j)

def part (x : Label → Int) (Y : ZM 4) (i j : Label) (w : Path) : Int :=
  if matchesEnds i j w then weight x Y w else 0

theorem part_eq (x : Label → Int) (Y : ZM 4) (i j u a b c d v : Label) :
    part x Y i j (u,a,b,c,d,v) =
    pick i j u v * (P (x u) (x a) (x b) (x c) (x d) (x v) *
                        (Y u a * Y a b * Y b c * Y c d * Y d v)) := by
  simp only [part,matchesEnds,Bool.and_eq_true,beq_iff_eq,weight,marks,
    nine_equation,edges,pick]
  split <;> simp

theorem grouped_entry (x : Label → Int) (Y : ZM 4) (i j : Label) :
    nine.matrix (diag x) Y i j =
    total (fun t => total (part x Y i j) (bundle t)) labellings := by
  rw [diagonal_nine,← tot_join]
  have e : total (weight x Y) (paths i j) =
      total (weight x Y) (selected i j) := by
    unfold selected
    rw [tot_filter]
    apply tot_congr
    intro w _
    cases h : live w <;> simp [dead x Y w,h]
  rw [e,tot_perm _ (classified i j)]
  unfold catalog
  rw [tot_filter]
  rfl

#print axioms classified
end CentralWords
