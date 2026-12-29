import CycleSelector
import PeriodicSeries

/-!
An actual finite list of positions for each periodic channel.
Every letter transition is a sum over a sublist. Copies, forks,
loop returns and departures are all accounted for.
-/
namespace MatrixWords.Binary

variable {s t k j d b cap p : Nat} {u v B : Word}
  {f g : Series} {V W U : List Series}

theorem flat_in {A B : Type} {l : List A} {a : A} (f : A → List B) (h : a ∈ l) :
    (f a).Sublist (l.flatMap f) := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact List.sublist_append_left _ _
    · exact (ih h).trans (List.sublist_append_right _ _)

def hubs (B : Word) (d b : Nat) (g : Series) :=
  (List.range d).map (fun j => orbit B d b j g)

def pieces (B : Word) (d b : Nat) (g : Series) :=
  (List.range d).flatMap (fun j => stairs B.tail (orbit B d b ((j+1)%d) g))

def wheel (B : Word) (d b : Nat) (g : Series) :=
  hubs B d b g ++ pieces B d b g

theorem hub_mem (hj : j < d) (B : Word) (b : Nat) (g : Series) :
    orbit B d b j g ∈ hubs B d b g := List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩

theorem wheel_size (pos : 0 < B.length) (d b : Nat) (g : Series) :
    (wheel B d b g).length = d*B.length := by
  simp only [wheel,hubs,pieces,List.length_append,List.length_map,List.length_flatMap,
    stairs_size,List.map_const',List.length_range,List.sum_replicate_nat,List.length_tail]
  rw [Nat.add_comm,← Nat.mul_succ,show (B.length-1).succ=B.length by omega]

theorem around (pos : 0 < B.length) (hj : j < d) (b : Nat) (g : Series) :
    Good (wheel B d b g) (delay B (orbit B d b ((j+1)%d) g)) := by
  let next := orbit B d b ((j+1)%d) g
  have sub : (stairs B.tail next).Sublist (pieces B d b g) :=
    flat_in (fun i => stairs B.tail (orbit B d b ((i+1)%d) g)) (List.mem_range.mpr hj)
  have one : Draw (hubs B d b g) next :=
    .single (hub_mem (Nat.mod_lt _ (by omega)) _ _ _)
  have get := (draw_chain B.tail one).raise
    (sub.append_left (hubs B d b g))
  intro a
  cases B with
  | nil => contradiction
  | cons c B =>
    rw [shift_delay]
    split
    · exact get
    · exact .zero _

theorem wheel_ok (pos : 0 < B.length) (hd : 0 < d) (b : Nat)
    (endOk : Good V g) : Aux V (wheel B d b g) := by
  intro f hf
  rcases List.mem_append.mp hf with h|h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    rw [orbit_step pos]
    apply Good.add _ (around pos (List.mem_range.mp hj) b g)
    split
    · exact endOk
    · exact Good.silent _
  · have aux : Aux (hubs B d b g) (pieces B d b g) :=
      Aux.join _ _ (fun j _ => wire B.tail
        (.single (hub_mem (Nat.mod_lt _ hd) B b g)))
    exact (aux f h).raise (List.sublist_append_right _ _)

def bank (B : Word) (l : List (Periodic cap)) (g : Series) :=
  l.flatMap fun e => wheel B e.val.1 e.val.2 g

theorem bank_ok (pos : 0 < B.length) (l : List (Periodic cap))
    (endOk : Good V g) : Aux V (bank B l g) :=
  Aux.join l _ (fun e _ => wheel_ok pos e.property.1 _ endOk)

theorem bank_size (pos : 0 < B.length) (l : List (Periodic cap)) (g : Series) :
    (bank B l g).length ≤ l.length*(cap*B.length) :=
  flat_size l _ (fun e _ => by
    rw [wheel_size pos]
    exact Nat.mul_le_mul_right _ e.property.2)

theorem bank_start (B : Word) (l : List (Periodic cap)) (g : Series) :
    Draw (bank B l g) (loopF B (series action l) g) := by
  induction l with
  | nil =>
    rw [series,loop_empty]
    exact .zero _
  | cons e l ih =>
    rw [series,loop_plus]
    have one : Draw (wheel B e.val.1 e.val.2 g) (loopF B (action e) g) := by
      have he := hub_mem e.property.1 B e.val.2 g
      rw [orbit_start] at he
      exact .single (List.mem_append_left _ he)
    have eq : plus (loopF B (series action l) g) (loopF B (action e) g) =
        plus (loopF B (action e) g) (loopF B (series action l) g) := by
      funext w; exact Int.add_comm _ _
    rw [eq]
    exact one.add ih

/-- L is a list of private positions. Every transition of the edge
itself is routed to L, so it may be added to other edges without
creating a coefficient greater than one at any matrix position. -/
def Attached (V : List Series) (N : Nat) (F : Series) :=
  ∃ L, L.length ≤ N ∧ Aux V L ∧ Good L F

theorem chain_attached (long : 2 ≤ u.length) (dest : f ∈ V) :
    Attached V u.length (delay u f) :=
  ⟨stairs u f,by simp,wire _ (.single dest),independent long _⟩

theorem periodic_attached (hu : 2 ≤ u.length) (hv : 2 ≤ v.length)
    (pos : 0 < B.length) (dest : f ∈ V) (l : List (Periodic cap)) :
    Attached V (u.length + v.length + l.length*(cap*B.length))
      (transfer u B v (series action l) f) := by
  let X := stairs v f
  let G := delay v f
  let Y := bank B l G
  let F := loopF B (series action l) G
  let Z := stairs u F
  have exitOk : Aux V X := wire _ (.single dest)
  have last : Good (V++X) G :=
    (independent hv f).raise (List.sublist_append_right _ _)
  have combined : Aux V (X++Y) := exitOk.extend (bank_ok pos l last)
  have hello : Draw (V++(X++Y)) F :=
    ((bank_start B l G).raise (List.sublist_append_right X _)).raise
      (List.sublist_append_right V _)
  refine ⟨(X++Y)++Z,?_,combined.extend (wire _ hello),?_⟩
  · have estimate : Y.length ≤ l.length*(cap*B.length) := bank_size pos l G
    simp only [List.length_append,X,Z,stairs_size]
    omega
  · exact (independent hu F).raise (List.sublist_append_right _ _)

#print axioms wheel_ok
#print axioms bank_size
#print axioms periodic_attached
end MatrixWords.Binary
