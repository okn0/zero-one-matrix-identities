import NetworkRealization

/-!
Enumerate walks by their sequence of edge visits and the number
of turns at each visit. A walk with the right spelling may visit
one edge many times or avoid an entire interval.
-/
namespace MatrixWords.Binary

abbrev Trip (A : Type) := List (Edge A × Nat)
abbrev Setup (A : Type) := Edge A → Device
abbrev Params (A : Type) := Edge A → Nat → Int

def issued {A : Type} (D : Setup A) (p : Trip A) : Word :=
  p.flatMap fun u => (D u.1).spelling u.2

def factors {A : Type} (x : Params A) (u : Edge A × Nat) : Int := x u.1 u.2

variable {A : Type} [DecidableEq A] {s t : A} {T : List (Edge A)}
  {D : Setup A} {x : Params A} {p : Trip A} {w : Word}

def trips (T : List (Edge A)) (D : Setup A) (t s : A) (w : Word) : List (Trip A) :=
  match w with
  | [] => if s=t then [[]] else []
  | a::v =>
    T.flatMap fun e =>
      if e.src=s then
        (List.range ((a::v).length+1)).flatMap fun r =>
          let part := (D e).spelling r
          if (a::v).take part.length = part then
            (trips T D t e.dst ((a::v).drop part.length)).map (List.cons (e,r))
          else []
      else []
termination_by w.length
decreasing_by
  have h := (D e).pay r
  simp only [List.length_drop,List.length_cons] at *
  omega

theorem trip_iff :
    p ∈ trips T D t s w ↔
      Walk s (p.map Prod.fst) t ∧ p.map Prod.fst ⊆ T ∧ issued D p = w := by
  induction p generalizing s w with
  | nil =>
    cases w with
    | nil =>
      rw [trips]
      by_cases e : s=t
      · subst s
        exact ⟨fun _ => ⟨.nil _,List.nil_subset _,rfl⟩,fun _ => by simp⟩
      · constructor
        · simp [e]
        · rintro ⟨h,_⟩; cases h; contradiction
    | cons a w =>
      rw [trips]
      constructor
      · intro h
        obtain ⟨e,_,mem⟩ := List.mem_flatMap.mp h
        split at mem
        · obtain ⟨r,_,mh⟩ := List.mem_flatMap.mp mem
          dsimp only at mh
          split at mh <;> simp at mh
        · contradiction
      · rintro ⟨_,_,e⟩; contradiction
  | cons u p ih =>
    obtain ⟨e,r⟩ := u
    have pos := (D e).pay r
    have form : issued D ((e,r)::p) = (D e).spelling r ++ issued D p := List.flatMap_cons
    cases w with
    | nil =>
      rw [trips,form]
      constructor
      · split <;> simp
      · rintro ⟨_,_,h⟩
        have := congrArg List.length h
        rw [List.length_append,List.length_nil] at this
        omega
    | cons a w =>
      rw [trips,form]
      constructor
      · intro h
        obtain ⟨f,hf,mem⟩ := List.mem_flatMap.mp h
        split at mem
        next src =>
          obtain ⟨b,_,mh⟩ := List.mem_flatMap.mp mem
          dsimp only at mh
          split at mh
          next he =>
            obtain ⟨q,hq,eq⟩ := List.mem_map.mp mh
            obtain ⟨heq,pe⟩ := List.cons.inj eq
            obtain ⟨ef,br⟩ := Prod.mk.inj heq
            subst f b q
            obtain ⟨walk,sub,word⟩ := ih.mp hq
            refine ⟨.cons src walk,List.cons_subset.mpr ⟨hf,sub⟩,?_⟩
            rw [word]
            exact (congrArg (· ++ _) he.symm).trans (List.take_append_drop _ _)
          next => contradiction
        next => contradiction
      · rintro ⟨walk,sub,word⟩
        cases walk with
        | cons src tail =>
          have len := congrArg List.length word
          rw [List.length_append] at len
          have le : r < (a::w).length+1 := by omega
          refine List.mem_flatMap.mpr ⟨e,sub List.mem_cons_self,?_⟩
          have st : e.src = s := src
          simp only [st,if_true]
          refine List.mem_flatMap.mpr ⟨r,List.mem_range.mpr le,?_⟩
          have pref : (a::w).take ((D e).spelling r).length = (D e).spelling r := by
            rw [← word,List.take_left]
          have suf : (a::w).drop ((D e).spelling r).length = issued D p := by
            rw [← word,List.drop_left]
          simp only [if_pos pref,suf]
          exact List.mem_map.mpr ⟨p,ih.mpr ⟨tail,
            fun _ h => sub (List.mem_cons_of_mem _ h),rfl⟩,rfl⟩

theorem trips_unique (ne : T.Nodup) (D : Setup A) (s t : A) (w : Word) :
    (trips T D t s w).Nodup := by
  cases w with
  | nil => rw [trips]; split <;> simp
  | cons a w =>
    rw [trips]
    apply nodup_join ne
    · intro e f p he hf
      split at he <;> try contradiction
      split at hf <;> try contradiction
      obtain ⟨r,_,m1⟩ := List.mem_flatMap.mp he
      obtain ⟨v,_,m2⟩ := List.mem_flatMap.mp hf
      dsimp only at m1 m2
      split at m1 <;> try contradiction
      split at m2 <;> try contradiction
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m1
      obtain ⟨_,_,eq⟩ := List.mem_map.mp m2
      exact (Prod.mk.inj (List.cons.inj eq).1).1.symm
    · intro e
      split
      · apply nodup_join List.nodup_range
        · intro r v p he hf
          dsimp only at he hf
          split at he <;> try contradiction
          split at hf <;> try contradiction
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
          obtain ⟨_,_,eq⟩ := List.mem_map.mp hf
          exact (Prod.mk.inj (List.cons.inj eq).1).2.symm
        · intro r
          dsimp only
          split
          · exact nodup_apply (trips_unique ne D e.dst t _) (fun _ _ h => (List.cons.inj h).2)
          · simp
      · simp
termination_by w.length
decreasing_by
  have h := (D e).pay r
  simp only [List.length_drop,List.length_cons] at *
  omega

def response (T : List (Edge A)) (D : Setup A) (x : Params A) (t s : A) : Series :=
  fun w => total (mon (factors x)) (trips T D t s w)

theorem responds (T : List (Edge A)) (D : Setup A) (x : Params A) (t : A) :
    Responds (response T D x t) T
      (fun e => (D e).applyTo (x e) (response T D x t e.dst)) := by
  intro s a w
  conv => lhs; unfold response; rw [trips,tot_join]
  apply tot_congr
  intro e _
  by_cases hs : e.src = s
  · rw [if_pos hs,if_pos hs,tot_join]
    dsimp only [Device.applyTo]
    rw [transfer_sum (D e).progress _ _ _ _ (Nat.le_refl _)]
    apply tot_congr
    intro r _
    dsimp only [Device.spelling]
    rw [delay_test]
    split
    · rw [tot_map]
      exact tot_scale _ _ _
    · simp
  · rw [if_neg hs,if_neg hs]
    rfl

#print axioms trip_iff
#print axioms trips_unique
#print axioms responds
end MatrixWords.Binary
