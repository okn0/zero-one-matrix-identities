import PassageLists

/-!
A single integer combination for all visits, including repeated
passages. We first combine channels on different edges, then sum the
result over all trips reading each word. No bound on the length of an
individual trip is used in this file.
-/
namespace MatrixWords.Binary

variable {A : Type} [DecidableEq A] {s t : A} {T : List (Edge A)}
  {D : Setup A} {x : Params A} {p : Trip A} {w : Word} {e : Edge A}
  {r : Nat} {g : Edge A → List Nat → Int}

def visits (e : Edge A) : Trip A → List Nat
 | [] => []
 | (f,r)::p => if f=e then r::visits e p else visits e p

def tensor (g : Edge A → List Nat → Int) (p : Trip A) : List (Edge A) → Int
 | [] => 1
 | e::es => g e (visits e p) * tensor g p es

def allowed (D : Setup A) (T : List (Edge A)) (z : Trip A → Int) :=
  ∃ x : Params A, (∀ e ∈ T, (D e).legal (x e)) ∧
    z = fun p => tensor (fun e => mon (x e)) p T

theorem tensor_equal {g f : Edge A → List Nat → Int}
    (eq : ∀ e ∈ T, g e = f e) (p : Trip A) :
    tensor g p T = tensor f p T := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [tensor,tensor,eq e List.mem_cons_self,ih
      (fun _ h => eq _ (List.mem_cons_of_mem _ h))]

theorem combine (nd : T.Nodup) (pick : ∀ e ∈ T, Span (D e).policy (g e)) :
    Span (allowed D T) (fun p => tensor g p T) := by
  induction T with
  | nil => exact .basic ⟨fun _ _ => 0,by simp,rfl⟩
  | cons e T ih =>
    obtain ⟨skip,rest⟩ := List.nodup_cons.mp nd
    let tail := fun p => tensor g p T
    have old : Span (allowed D T) tail :=
      ih rest (fun _ h => pick _ (List.mem_cons_of_mem _ h))
    let L := fun (f : List Nat → Int) (p : Trip A) => f (visits e p) * tail p
    refine Span.map (L:=L) ?_ ?_ ?_ (pick e List.mem_cons_self)
    · funext p; simp [L,originVec]
    · intro u v; funext p; simp [L,minus,Int.sub_mul]
    · rintro _ ⟨a,ha,rfl⟩
      let R := fun (f : Trip A → Int) (p : Trip A) => mon a (visits e p) * f p
      refine Span.map (L:=R) ?_ ?_ ?_ old
      · funext p; simp [R,originVec]
      · intro u v; funext p; simp [R,minus,Int.mul_sub]
      · rintro _ ⟨x,hx,rfl⟩
        let y := fun f => if f=e then a else x f
        have same (f) (hf : f ∈ T) : y f = x f :=
          if_neg (show f ≠ e from fun h => skip (h ▸ hf))
        refine .basic ⟨y,?_,?_⟩
        · intro f hf
          rcases List.mem_cons.mp hf with rfl|h
          · simpa [y] using ha
          · rw [same _ h]
            exact hx _ h
        · funext p
          have eq := tensor_equal (g:=fun f => mon (y f)) (f:=fun f => mon (x f))
            (T:=T) (fun f hf => by rw [same _ hf]) p
          simp only [R,tensor,eq,show y e = a by simp [y]]

theorem unchanged (skip : e ∉ T) (g : Edge A → List Nat → Int) (p : Trip A) (r : Nat) :
    tensor g ((e,r)::p) T = tensor g p T := by
  induction T with
  | nil => rfl
  | cons f T ih =>
    have h : e ≠ f ∧ e ∉ T := by simpa using skip
    rw [tensor,tensor,visits,if_neg h.1,ih h.2]

theorem one_visit (nd : T.Nodup) (mem : e ∈ T) (x : Params A) (p : Trip A) (r : Nat) :
    tensor (fun f => mon (x f)) ((e,r)::p) T =
      x e r * tensor (fun f => mon (x f)) p T := by
  induction T with
  | nil => contradiction
  | cons f T ih =>
    obtain ⟨skip,nd'⟩ := List.nodup_cons.mp nd
    by_cases eq : e=f
    · subst f
      rw [tensor,tensor,visits,if_pos rfl,mon,unchanged skip,Int.mul_assoc]
    · rw [tensor,tensor,visits,if_neg eq,ih nd' ((List.mem_cons.mp mem).resolve_left eq)]
      rw [← Int.mul_assoc,Int.mul_comm _ (x e r),Int.mul_assoc]

theorem expanded (nd : T.Nodup) (sub : p.map Prod.fst ⊆ T) (x : Params A) :
    tensor (fun e => mon (x e)) p T = mon (factors x) p := by
  induction p with
  | nil =>
    clear nd sub
    induction T with
    | nil => rfl
    | cons e T ih => rw [tensor,ih,visits,mon,Int.one_mul]
  | cons u p ih =>
    obtain ⟨e,r⟩ := u
    have he : e ∈ T := sub List.mem_cons_self
    rw [one_visit nd he,ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
    rfl

def collect (T : List (Edge A)) (D : Setup A) (s t : A) (z : Trip A → Int) : Series :=
  fun w => total z (trips T D t s w)

theorem assembled {l : List A} {n : Nat}
    (nl : l.Nodup) (nd : T.Nodup) (cover : ∀ e ∈ T, e.dst ∈ l)
    (build : ∀ e ∈ T, D e |>.Builds e.sym)
    (hs : s ∈ l) (size : l.length + expense T D ≤ n)
    (pick : ∀ e ∈ T, Span (D e).policy (g e)) (t : A) :
    Span (Row n) (collect T D s t (fun p => tensor g p T)) := by
  refine Span.map (L:=collect T D s t) ?_ ?_ ?_ (combine nd pick)
  · funext w; exact tot_zero (fun _ _ => rfl)
  · intro u v; funext w
    simp only [collect,minus]
    induction trips T D t s w with
    | nil => rfl
    | cons b l ih => simp only [total_cons,ih,minus]; omega
  · rintro _ ⟨x,hx,rfl⟩
    have eq : collect T D s t (fun p => tensor (fun e => mon (x e)) p T) =
        response T D x t s := by
      funext w
      apply tot_congr
      exact fun p h => expanded nd (trip_iff.mp h).2.1 x
    rw [eq]
    exact realize_network nl nd cover build hx (responds T D x t) hs size

#print axioms combine
#print axioms assembled
end MatrixWords.Binary
