import GenericCoefficients
import IntegerExtrapolation

/-!
Realizing a list of integer series by matrices with binary entries.
At each letter we may draw from a sublist, using each position once.
Equal functions at different positions are allowed. Consequently the
construction can make disjoint copies of equal circuits.
-/
namespace MatrixWords.Binary

abbrev Series := Word → Int

def shift (a : Nat) (f : Series) : Series := fun w => f (a::w)
def silent : Series := originVec Word
def merge (l : List Series) : Series := fun w => total (fun f => f w) l

def Draw (V : List Series) (f : Series) :=
  ∃ U, U.Sublist V ∧ f = merge U

def Good (V : List Series) (f : Series) := ∀ a, Draw V (shift a f)
def Closed (V : List Series) := ∀ f ∈ V, Good V f

variable {U V W X Y : List Series} {f g : Series} {n : Nat}

theorem Draw.zero (V : List Series) : Draw V silent := ⟨[],List.nil_sublist _,rfl⟩

theorem Draw.single (mem : f ∈ V) : Draw V f := by
  exact ⟨[f],List.singleton_sublist.mpr mem,by funext w; simp [merge]⟩

theorem Draw.raise (h : Draw V f) (sub : V.Sublist W) : Draw W f := by
  obtain ⟨U,le,eq⟩ := h
  exact ⟨_,le.trans sub,eq⟩

theorem Draw.add (hf : Draw V f) (hg : Draw W g) : Draw (V++W) (plus f g) := by
  obtain ⟨U,a,rfl⟩ := hf
  obtain ⟨X,b,rfl⟩ := hg
  exact ⟨_,a.append b,by funext w; simp [plus,merge,tot_append]⟩

theorem Good.raise (h : Good V f) (sub : V.Sublist W) : Good W f :=
  fun a => (h a).raise sub

theorem Good.silent (V : List Series) : Good V silent := fun _ => Draw.zero V

theorem Good.add (hf : Good V f) (hg : Good W g) : Good (V++W) (plus f g) :=
  fun a => (hf a).add (hg a)

theorem realize_sublist (sub : U.Sublist V) :
    ∃ b : Fin V.length → Int, (∀ i, b i = 0 ∨ b i = 1) ∧
    ∀ w, merge U w = total (fun i => b i * V.get i w) (List.finRange V.length) := by
  induction sub with
  | slnil => exact ⟨fun _ => 0,fun _ => Or.inl rfl,fun _ => rfl⟩
  | @cons U V f _ ih =>
    obtain ⟨b,hb,eq⟩ := ih
    refine ⟨Fin.cases 0 b,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i => exact hb i
    · intro w
      simp only [List.length_cons,List.finRange_succ,total_cons,tot_map]
      change merge U w = 0 * f w + total (fun i => b i * V.get i w) (List.finRange V.length)
      rw [Int.zero_mul,Int.zero_add,eq]
  | @cons_cons U V f _ ih =>
    obtain ⟨b,hb,eq⟩ := ih
    refine ⟨Fin.cases 1 b,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact Or.inr rfl
      | succ i => exact hb i
    · intro w
      simp only [List.length_cons,List.finRange_succ,total_cons,tot_map]
      change f w + merge U w = 1 * f w + total (fun i => b i * V.get i w) (List.finRange V.length)
      rw [Int.one_mul,eq]

def Bits (M : Family n Int) := ∀ a i j, M a i j = 0 ∨ M a i j = 1

def Row (n : Nat) (f : Series) := ∃ (M : Family n Int) (i j : Fin n),
  Bits M ∧ f = fun w => matrixWord M w i j

theorem Closed.transition (closed : Closed V) :
    ∃ M : Family V.length Int, Bits M ∧
      ∀ a i w, V.get i (a::w) =
        total (fun j => M a i j * V.get j w) (List.finRange V.length) := by
  have get (a : Nat) (i : Fin V.length) :
      ∃ b : Fin V.length → Int, (∀ j, b j = 0 ∨ b j = 1) ∧
        ∀ w, V.get i (a::w) = total (fun j => b j * V.get j w) (List.finRange V.length) := by
    obtain ⟨l,hl,e⟩ := closed _ (List.get_mem _ _) a
    obtain ⟨b,hb,eq⟩ := realize_sublist hl
    exact ⟨b,hb,fun w => (congrFun e w).trans (eq w)⟩
  obtain ⟨M,hM⟩ := Classical.axiomOfChoice (fun a => Classical.axiomOfChoice (get a))
  exact ⟨M,fun a i => (hM a i).1,fun a i => (hM a i).2⟩

theorem Span.zact {A : Type} {T : (A → Int) → Prop} {u : A → Int}
    (inS : Span T u) (c : Int) : Span T (fun i => c * u i) := by
  have steps (n : Nat) : Span T (fun i => (n:Int) * u i) := by
    induction n with
    | zero =>
      have eq : (fun i => ((0:Nat):Int) * u i) = originVec A := by
        funext i; simp [originVec]
      rw [eq]; exact .zero
    | succ n ih =>
      have eq : (fun i => ((n+1:Nat):Int) * u i) = plus (fun i => (n:Int)*u i) u := by
        funext i; simp [plus,Int.add_mul]
      rw [eq]
      exact ih.add inS
  cases c with
  | ofNat n => exact steps n
  | negSucc n =>
    have eq : (fun i => (Int.negSucc n) * u i) =
        minus (originVec A) (fun i => ((n+1:Nat):Int)*u i) := by
      funext i; simp [originVec,minus,Int.negSucc_eq,Int.neg_mul]
    rw [eq]
    exact .sub .zero (steps _)

theorem Span.sum {A B : Type} {T : (A → Int) → Prop} (l : List B)
    (term : B → A → Int) (h : ∀ b ∈ l, Span T (term b)) :
    Span T (fun i => total (fun b => term b i) l) := by
  induction l with
  | nil => exact .zero
  | cons b l ih =>
    exact (h _ List.mem_cons_self).add (ih (fun _ he => h _ (List.mem_cons_of_mem _ he)))

theorem Closed.read (closed : Closed V) (mem : f ∈ V) :
    Span (Row V.length) f := by
  obtain ⟨M,bits,step⟩ := closed.transition
  let l := List.finRange V.length
  have eq (w : Word) (i : Fin V.length) :
      V.get i w = total (fun j => V.get j [] * matrixWord M w i j) l := by
    induction w generalizing i with
    | nil =>
      let q := fun j => V.get j [] * matrixWord M [] i j
      have he : total q l = q i := by
        apply tot_single q (indices _) (List.mem_finRange _)
        intro j _ ne
        simp [q,matrixWord,Ne.symm ne]
      exact (show V.get i [] = q i by simp [q,matrixWord]).trans he.symm
    | cons a w ih =>
      rw [step]
      change total _ l = _
      have trans := tot_swap l l
        (fun u j => M a i u * (V.get j [] * matrixWord M w u j))
      refine Eq.trans ?_ (trans.trans ?_)
      · apply tot_congr
        intro u _
        rw [ih,tot_scale]
      · apply tot_congr
        intro j _
        rw [matrixWord,mmul,← tot_scale]
        apply tot_congr
        intro u _
        grind
  obtain ⟨i,rfl⟩ := List.get_of_mem mem
  rw [show V.get i = _ from funext (fun w => eq w i)]
  apply Span.sum l (fun j w => V.get j [] * matrixWord M w i j)
  exact fun j _ => Span.zact (.basic ⟨M,i,j,bits,rfl⟩) _

theorem realize (closed : Closed V) (mem : f ∈ V) (size : V.length ≤ n) :
    Span (Row n) f := by
  let W := V ++ List.replicate (n - V.length) silent
  have len : W.length = n := by simp [W]; omega
  have ok : Closed W := by
    intro g hg
    rcases List.mem_append.mp hg with hv|hs
    · exact (closed _ hv).raise (List.sublist_append_left _ _)
    · have eq := (List.mem_replicate.mp hs).2
      subst g
      exact Good.silent _
  have h := ok.read (f:=f) (List.mem_append_left _ mem)
  rw [len] at h
  exact h

#print axioms Closed.transition
#print axioms realize
end MatrixWords.Binary
