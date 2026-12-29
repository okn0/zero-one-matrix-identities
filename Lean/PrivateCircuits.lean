import OrderedWalk

/-! Private directed circuits and the two classes of vertices in a record. -/
namespace MatrixWords
abbrev Port (K : Type) := K × Nat

inductive Site (K : Type) where
  | main (key : K) (level index : Nat)
  | aux (entry : Port K) (level : Nat)
deriving DecidableEq, Repr

abbrev Step (K : Type) := Edge (Site K)
abbrev Trace (K : Type) := List (Step K)

variable {K : Type} {p q : Port K}

def gate (u : Port K) := Site.main u.1 0 u.2
@[simp] theorem gate_inj {u v : Port K} : gate u = gate v ↔ u = v := by
  cases u; cases v; simp [gate]

def region (u : Port K) : Site K → Prop
  | .main k t j => t = 0 ∧ (k,j) = u
  | .aux v _ => v = u

@[simp] theorem region_gate (u v : Port K) : region u (gate v) ↔ v = u := by
  simp [region,gate]

def station (u : Port K) : Nat → Site K
  | 0 => gate u
  | n+1 => .aux u (n+1)

@[simp] theorem in_station (u : Port K) (n : Nat) :
    region u (station u n) := by
  cases n <;> simp [station,region,gate]

@[simp] theorem station_inj {u : Port K} {m n : Nat} :
    station u m = station u n ↔ m = n := by
  cases m <;> cases n <;> simp [station,gate]

def back (u : Port K) : Word → Trace K
  | [] => []
  | a::xs => ⟨station u (xs.length+1), a, station u xs.length⟩ :: back u xs

def turn (u : Port K) : Word → Trace K
  | [] => []
  | a::xs => ⟨gate u, a, station u xs.length⟩ :: back u xs

def turns (u : Port K) (w : Word) (r : Nat) : Trace K :=
  (List.replicate r (turn u w)).flatten

def copies (w : Word) (r : Nat) : Word := (List.replicate r w).flatten

@[simp] theorem back_letters (u : Port K) (w : Word) :
    Letters (back u w) = w := by
  induction w with
  | nil => rfl
  | cons a x ih =>
    unfold Letters at *
    simp [back,ih]

@[simp] theorem turn_letters (u : Port K) (w : Word) :
    Letters (turn u w) = w := by
  cases w with
  | nil => rfl
  | cons a x => exact congrArg (List.cons a) (back_letters u x)

@[simp] theorem turns_letters (u : Port K) (w : Word) (r : Nat) :
    Letters (turns u w r) = copies w r := by
  simp only [Letters,turns,copies,List.map_flatten,List.map_replicate]
  rw [show List.map Edge.sym (turn u w) = w from turn_letters u w]

theorem back_walk (u : Port K) (w : Word) :
    Walk (station u w.length) (back u w) (gate u) := by
  induction w with
  | nil => exact .nil _
  | cons a x ih => exact .cons rfl ih

theorem turn_walk (u : Port K) (w : Word) :
    Walk (gate u) (turn u w) (gate u) := by
  cases w with
  | nil => exact .nil _
  | cons a x => exact .cons rfl (back_walk u x)

theorem turns_walk (u : Port K) (w : Word) (r : Nat) :
    Walk (gate u) (turns u w r) (gate u) := by
  unfold turns
  induction r with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons]
    exact (turn_walk u w).join ih

theorem back_levels {w : Word} {e : Step K} (he : e ∈ back p w) :
    ∃ i < w.length, e.src = station p (i+1) ∧ e.dst = station p i := by
  induction w with
  | nil => simp [back] at he
  | cons a x ih =>
    rw [back] at he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨x.length, Nat.lt_succ_self _, rfl, rfl⟩
    obtain ⟨i,hi,rest⟩ := ih he
    exact ⟨i,Nat.lt_succ_of_lt hi,rest⟩

theorem lock_cons {V : Type} {I : V → Prop} {es : List (Edge V)}
    {e : Edge V} (old : Locked I es) (src : I e.src) (dst : I e.dst)
    (fresh : ∀ f ∈ es, e.src ≠ f.src) : Locked I (e::es) := by
  constructor
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨src,dst⟩
    · exact old.1 f hf
  · intro f hf g hg eq
    have ff := List.mem_cons.mp hf
    have gg := List.mem_cons.mp hg
    clear hf hg
    rcases ff with rfl | hf <;> rcases gg with rfl | hg
    · rfl
    · exact False.elim (fresh g hg eq)
    · exact False.elim (fresh f hf eq.symm)
    · exact old.2 f hf g hg eq

theorem back_locked (p : Port K) (w : Word) :
    Locked (region p) (back p w) := by
  induction w with
  | nil => simp [back, Locked]
  | cons a x ih =>
    rw [back]
    apply lock_cons ih (in_station p (x.length+1)) (in_station p x.length)
    intro e he
    obtain ⟨i,hi,src,_⟩ := back_levels he
    change station p (x.length+1) ≠ e.src
    intro eq
    rw [src,station_inj] at eq
    omega

theorem turn_locked (p : Port K) (w : Word) :
    Locked (region p) (turn p w) := by
  cases w with
  | nil => simp [turn, Locked]
  | cons a x =>
    rw [turn]
    apply lock_cons (back_locked p x) (by simp) (in_station p _)
    intro e he
    obtain ⟨i,_,src,_⟩ := back_levels he
    simp [src,station,gate]

theorem turn_of_turns {w : Word} {r : Nat} {e : Step K}
    (h : e ∈ turns p w r) : e ∈ turn p w := by
  obtain ⟨l,hl,he⟩ := List.mem_flatten.mp h
  rw [(List.mem_replicate.mp hl).2] at he
  exact he

theorem turns_locked (p : Port K) (w : Word) (r : Nat) :
    Locked (region p) (turns p w r) := by
  have ht := turn_locked p w
  exact ⟨fun e he => ht.1 e (turn_of_turns he),
    fun e he f hf => ht.2 e (turn_of_turns he) f (turn_of_turns hf)⟩

theorem region_unique {x : Site K} (hp : region p x) (hq : region q x) : p = q := by
  cases x <;> simp only [region] at * <;> grind

theorem region_level {k : K} {t j : Nat} (h : region p (.main k t j)) : t = 0 :=
  h.1

@[simp] theorem turns_nil (p : Port K) (w : Word) : turns p w 0 = [] := rfl

#print axioms turns_locked
#print axioms turns_walk
end MatrixWords
