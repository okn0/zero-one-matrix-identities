import FreshArm

/-! A list of arms in the order used by the polynomial. The second
pair is removed across a whole prefix, with sign +1. -/
namespace StarWords
open Lean.Grind Slots
variable {A : Type} {r : Nat}

namespace Op
variable [DecidableEq A]
theorem basis_ne {a b : A} (h : a ≠ b) (f : Form A) (l : List A) :
    basis a f (b::l) = -basis a (fun q => f (b::q)) l := by
  simp only [basis,gen,MatrixWords.AL.pick,if_neg h,Int.zero_mul,Int.zero_sub]

theorem pair_take {a b : A} (w l : List A) (ne : a ≠ b) (ha : a ∉ w++l)
    (hb : b ∉ w++l) (f : Form A) :
    basis a (basis b f) (w++a::b::l) = f (w++l) := by
  induction w generalizing f with
  | nil =>
    simp only [List.nil_append] at *
    rw [basis_head (by simp [ne,ha]),basis_head hb]
  | cons c w ih =>
    simp only [List.cons_append,List.mem_cons,_root_.not_or] at ha hb
    simp only [List.cons_append,basis_ne ha.1,basis_ne hb.1,act_neg,
      ih ha.2 hb.2,Int.neg_neg]
end Op

namespace Star
def left (i : Fin r) : Fin (2*r) := ⟨2*i.val,by omega⟩
def right (i : Fin r) : Fin (2*r) := ⟨2*i.val+1,by omega⟩
def u (i : Fin r) := plain false (left i)
def v (i : Fin r) := plain false (right i)
def s (i : Fin r) := plain true (left i)
def t (i : Fin r) := plain true (right i)
abbrev Lab (r : Nat) := Slots (2*r)

def branch (i : Fin r) : Branch (Lab r) :=
  ⟨Op.basis (u i),Op.basis (v i),Op.basis (s i),Op.basis (t i),
    Op.basis_odd _,Op.basis_odd _,Op.basis_odd _,Op.basis_odd _⟩
def arm (i : Fin r) := (branch i).arm
def weight (i : Fin r) (a : Lab r) :=
  if a=u i ∨ a=v i ∨ a=s i ∨ a=t i then 1 else 0

def first (l : List (Fin r)) := l.flatMap (fun i => [u i,v i])
def second (l : List (Fin r)) := l.flatMap (fun i => [s i,t i])
def labels (l : List (Fin r)) := first l ++ second l
def build : List (Fin r) → Seed (Even (Lab r))
 | [] => .origin _
 | i::l => (build l).grow (arm i)

theorem indices (r : Nat) :
    (List.finRange r).flatMap (fun i => [left i,right i])= List.finRange (2*r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have q : (List.finRange (2*(r+1))) =
        0 :: (⟨1,by omega⟩:Fin (2*(r+1))) ::
        (List.finRange (2*r)).map (fun i => (⟨i.val+2,by omega⟩:Fin (2*(r+1)))) := by
      apply List.ext_getElem
      · simp;omega
      intro i h k
      cases i with
      | zero => simp
      | succ i =>
        cases i with
        | zero => simp
        | succ i => simp
    rw [q,← ih,List.finRange_succ,List.flatMap_cons,List.flatMap_map,List.map_flatMap]
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil]
    have z : left (0:Fin (r+1))=0 := rfl
    rw [z]
    congr 2

theorem all_labels (r : Nat) : labels (List.finRange r)=order (2*r) := by
  simp only [labels,first,second,order,row,← indices r,List.map_flatMap,
    List.map_cons,List.map_nil,u,v,s,t]

theorem quad (i : Fin r) : Quadratic (weight i) 2 (arm i) := by
  have hu := Op.basis_order (weight i) (u i)
  have hv := Op.basis_order (weight i) (v i)
  have hs := Op.basis_order (weight i) (s i)
  have ht := Op.basis_order (weight i) (t i)
  simp only [show weight i (u i)=1 by simp [weight],show weight i (v i)=1 by simp [weight],
    show weight i (s i)=1 by simp [weight],show weight i (t i)=1 by simp [weight]] at *
  exact ⟨hu.mul hv,hu.mul ht,hs.mul hv,hs.mul ht⟩

theorem foreign {i j : Fin r} (ne : i≠j) :
    weight i (u j) = 0 ∧ weight i (v j) = 0 ∧ weight i (s j)=0 ∧ weight i (t j)=0 := by
  simp [weight,u,v,s,t,plain,left,right,Fin.ext_iff]
  all_goals omega

theorem far {i j : Fin r} (ne : i≠j) : Quadratic (weight i) 0 (arm j) := by
  obtain ⟨a,b,c,d⟩ := foreign ne
  have hu := Op.basis_order (weight i) (u j)
  have hv := Op.basis_order (weight i) (v j)
  have hs := Op.basis_order (weight i) (s j)
  have ht := Op.basis_order (weight i) (t j)
  rw [a] at hu;rw [b] at hv;rw [c] at hs;rw [d] at ht
  exact ⟨hu.mul hv,hu.mul ht,hs.mul hv,hs.mul ht⟩

theorem old {i : Fin r} {l : List (Fin r)} (ne : i∉l) : Quiet (weight i) (build l) := by
  induction l with
  | nil => exact Quiet.origin
  | cons j l ih =>
    simp only [List.mem_cons,_root_.not_or] at ne
    exact (ih ne.2).grow (far ne.1)

theorem lab_far {i : Fin r} {l : List (Fin r)} (ne : i∉l) :
    ∀ a ∈ labels l, weight i a=0 := by
  intro a h
  simp only [labels,first,second,List.mem_append,List.mem_flatMap,List.mem_cons,
    List.not_mem_nil,or_false] at h
  rcases h with ⟨j,hj,e⟩|⟨j,hj,e⟩
  · obtain ⟨a,b,_⟩ := foreign (show i≠j from fun q => ne (q ▸ hj))
    rcases e with rfl|rfl <;> assumption
  · obtain ⟨_,_,a,b⟩ := foreign (show i≠j from fun q => ne (q ▸ hj))
    rcases e with rfl|rfl <;> assumption

theorem fresh {i : Fin r} {l : List (Fin r)} (ne : i∉l) :
    Fresh (weight i) (arm i) (labels (i::l)) (labels l) := by
  have nu : u i∉labels l := fun h => by simpa [weight] using lab_far ne _ h
  have nv : v i∉labels l := fun h => by simpa [weight] using lab_far ne _ h
  have ns : s i∉labels l := fun h => by simpa [weight] using lab_far ne _ h
  have nt : t i∉labels l := fun h => by simpa [weight] using lab_far ne _ h
  have e : labels (i::l) = u i :: v i :: (first l ++ s i :: t i :: second l) := rfl
  refine ⟨quad i,?_,?_⟩
  · rw [e]
    simp only [charge,List.map_cons,List.map_append,List.sum_append,List.sum_cons,
      show weight i (u i)=1 by simp [weight],show weight i (v i)=1 by simp [weight],
      show weight i (s i)=1 by simp [weight],show weight i (t i)=1 by simp [weight]]
    omega
  · intro x
    have uv : u i≠v i := by simp [u,v,plain,left,right,Fin.ext_iff]
    have st : s i≠t i := by simp [s,t,plain,left,right,Fin.ext_iff]
    have au : u i∉v i::(first l++s i::t i::second l) := by
      simp only [labels,List.mem_append,_root_.not_or] at nu
      simp [uv,nu.1,nu.2,show u i≠s i by simp [u,s,plain],show u i≠t i by simp [u,t,plain]]
    have av : v i∉first l++s i::t i::second l := by
      simp only [labels,List.mem_append,_root_.not_or] at nv
      simp [nv.1,nv.2,show v i≠s i by simp [v,s,plain],show v i≠t i by simp [v,t,plain]]
    rw [e]
    change Op.basis (u i) (Op.basis (v i) (Op.basis (s i) (Op.basis (t i)
      (x.val Op.empty)))) _ = _
    rw [Op.basis_head au,Op.basis_head av,Op.pair_take _ _ st ns nt]
    rfl

end Star
#print axioms Star.fresh
end StarWords
