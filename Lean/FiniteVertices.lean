import LogarithmicRecords

/-!
Relabelling the whole record in Fin n. The inverse is needed only
on covered vertices, and injectivity is not required anywhere else.
-/
namespace MatrixWords
variable {V U : Type} {x z : V} {es : List (Edge V)} {vs : List V}
  {w : Word} {n k q D : Nat}

def Edge.rename (f : V → U) (e : Edge V) : Edge U :=
  ⟨f e.src,e.sym,f e.dst⟩

theorem Walk.rename (f : V → U) (h : Walk x es z) :
    Walk (f x) (es.map (Edge.rename f)) (f z) := by
  induction h with
  | nil => exact .nil _
  | cons hs _ ih => exact .cons (congrArg f hs) ih

@[simp] theorem rename_letters (f : V → U) (es : List (Edge V)) :
    Letters (es.map (Edge.rename f)) = Letters es := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (List.cons e.sym) ih

theorem covered_return (f : V → U) (g : U → V)
    (ret : ∀ v ∈ vs, g (f v) = v)
    (h : Walk x es z) (hi : x ∈ vs) (hd : ∀ e ∈ es, e.dst ∈ vs) :
    g (f z) = z ∧ ((es.map (Edge.rename f)).map (Edge.rename g)) = es := by
  induction h with
  | nil => exact ⟨ret _ hi,rfl⟩
  | @cons x y e es start _ ih =>
    have dest := hd e List.mem_cons_self
    obtain ⟨fin,eq⟩ := ih dest (fun _ m => hd _ (List.mem_cons_of_mem _ m))
    refine ⟨fin,?_⟩
    rw [List.map_cons,List.map_cons,eq]
    have back : Edge.rename g (Edge.rename f e) = e := by
      unfold Edge.rename
      simp only [ret _ (start ▸ hi : e.src ∈ vs),ret _ dest]
    rw [back]

theorem Extremal.rename (f : V → U) (g : U → V)
    (ret : ∀ v ∈ vs, g (f v) = v) (h : Extremal x es z)
    (hi : x ∈ vs) (hd : ∀ e ∈ es, e.dst ∈ vs) :
    Extremal (f x) (es.map (Edge.rename f)) (f z) := by
  obtain ⟨hz,back⟩ := covered_return f g ret h.1 hi hd
  refine ⟨h.1.rename f,?_⟩
  intro ms walk per
  have prev := walk.rename g
  have same := per.map (Edge.rename g)
  rw [ret x hi,hz] at prev
  rw [back] at same
  rcases h.2 _ prev same with eq | lt
  · left
    rw [← eq]
    have fixed (e) (he : e ∈ es) : Edge.rename g (Edge.rename f e) = e := by
      rw [List.map_map,← List.map_id es] at back
      rw [List.map_map] at back
      exact (List.map_inj_left.mp back) e he
    rw [List.map_map]
    exact (List.map_id ms).symm.trans (List.map_congr_left (by
      intro a ha
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp (per.mem_iff.mp ha)
      exact congrArg (Edge.rename f) (fixed e he).symm))
  · rw [rename_letters] at lt
    right
    rwa [rename_letters]

theorem tabulate (hi : x ∈ vs) (len : vs.length ≤ n) :
    ∃ (f : V → Fin n) (g : Fin n → V), ∀ v ∈ vs, g (f v) = v := by
  let g : Fin n → V := fun i => vs[i.val]?.getD x
  have one (v : V) : ∃ i, v ∈ vs → g i = v := by
    by_cases hv : v ∈ vs
    · obtain ⟨i,h,e⟩ := List.mem_iff_getElem.mp hv
      exact ⟨⟨i,Nat.lt_of_lt_of_le h len⟩,fun _ => by simp [g,List.getElem?_eq_getElem h,e]⟩
    · obtain ⟨i,h,_⟩ := List.mem_iff_getElem.mp hi
      exact ⟨⟨i,Nat.lt_of_lt_of_le h len⟩,fun hh => False.elim (hv hh)⟩
  obtain ⟨f,prop⟩ := Classical.axiomOfChoice one
  exact ⟨f,g,prop⟩

theorem Certificate.realize (h : Certificate w n) :
    ∃ (i j : Fin n) (ms : List (Edge (Fin n))), Extremal i ms j ∧ Letters ms = w := by
  obtain ⟨x,z,es,vs,ext,spell,source,cover,len⟩ := h
  obtain ⟨f,g,ret⟩ := tabulate source len
  exact ⟨_,_,_,ext.rename f g ret source cover,(rename_letters f es).trans spell⟩

theorem matrix_record (hq : 2 ≤ q) (order : q^k ≤ n) (size : 4608*D ≤ (k+1)*n)
    (len : w.length ≤ D) (hw : ∀ a ∈ w, a < q) :
    ∃ (i j : Fin n) (ms : List (Edge (Fin n))), Extremal i ms j ∧ Letters ms = w :=
  (record_in_order hq order size len hw).realize

#print axioms Extremal.rename
#print axioms matrix_record
end MatrixWords
