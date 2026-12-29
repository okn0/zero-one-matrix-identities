import LongIntervals

/-! Charge a single gate per piece, ordinary private paths by length,
and compressible private paths by the cheaper bound. Charges are all
scaled by p. The only remaining vertices are the shared interiors. -/
namespace MatrixWords.Binary
open Point

noncomputable def toll (p : Nat) (w : Word) : Nat := by
  classical
  exact if w.length = 1 then 0 else
    if Cheap p w then 4*w.length else p*w.length

noncomputable def fee (p : Nat) {A : Type} (a : Part A) : Nat :=
  p + match a.dst with
    | .own _ _ => toll p a.word
    | .link .. => 0

noncomputable def price (p : Nat) {A : Type} (bs : List (Part A)) :=
  (bs.map (fee p)).sum

variable {A : Type} {C : Layout A} {g h : Gate A}
  {p n k i z t : Nat} {w u η : Word} {bs cs : List (Part A)} {a : Part A}
  {e : Edge (Point A)} {m : A} {L : List (Point A)}

theorem toll_short (hp : 2 ≤ p) (w : Word) : toll p w ≤ 4*p*w.length := by
  have large := Nat.mul_le_mul_right w.length hp
  rw [toll]
  split
  · omega
  · split <;> rw [Nat.mul_assoc] <;> omega

theorem toll_long (h : Cheap p w) : toll p w ≤ 4*w.length := by
  rw [toll]; split
  · omega
  · omega

@[simp] theorem toll_single (p a : Nat) : toll p [a] = 0 := by simp [toll]

@[simp] theorem price_append (p : Nat) (bs cs : List (Part A)) :
    price p (bs++cs) = price p bs + price p cs := by simp [price]

@[simp] theorem price_cons (p : Nat) (a : Part A) (bs : List (Part A)) :
    price p (a::bs) = fee p a + price p bs := by simp [price]

theorem available_device (p : Nat) (e : Edge (Point A)) :
    ∃ D : Device, D.original = text e ∧ D.Builds e.sym ∧ D.Selects ∧
      p*D.budget ≤ toll p (text e) := by
  have pos : 0 < (text e).length := by unfold text; split <;> simp
  have init : (text e).length = 1 → text e = [e.sym] := by
    unfold text; split <;> simp
  let D := Device.plain (text e) pos
  by_cases one : (text e).length = 1
  · exact ⟨D,Device.plain_original _,Device.plain_builds pos init,
      Device.plain_selects pos,by simp [toll,D,Device.plain,one]⟩
  by_cases save : Cheap p (text e)
  · have keep := save
    obtain ⟨C,hc,lc,bc,cost⟩ := keep
    exact ⟨C,hc,bc _,lc,by rw [toll,if_neg one,if_pos save]; exact cost⟩
  · exact ⟨D,Device.plain_original _,Device.plain_builds pos init,
      Device.plain_selects pos,by simp [toll,D,Device.plain,one,save]⟩

def Internal (C : Layout A) (L : List (Point A)) (a : Part A) :=
  ∀ m z η, a.dst = .link m z η →
    ∀ u : Word, 0 < u.length → u.length ≤ a.body.length →
      inside m u.length (z+(C m).place u η) ∈ L

theorem node_covered (interior : Internal C L a)
    (dst : a.dst = .link m z η) (short : u.length ≤ a.body.length) :
    node C m z η u ∈ L ∨ node C m z η u = door a.dst := by
  cases u with
  | nil => exact Or.inr (by rw [dst]; rfl)
  | cons c u => exact Or.inl (interior m z η dst _ (by simp) short)

theorem part_covered (ok : a.ok C) (interior : Internal C L a) (mem : e ∈ draw C a) :
    e.dst ∈ L ∨ e.dst = door a.dst := by
  rcases List.mem_cons.mp mem with rfl|he
  · change aim C a ∈ L ∨ aim C a = _
    cases dst : a.dst with
    | own => right; simp [aim,dst]
    | link m z η =>
      simp only [aim,dst]
      rw [← dst]
      exact node_covered interior dst (Nat.le_refl _)
  · cases dst : a.dst with
    | own => simp [rest,dst] at he
    | link m z η =>
      simp only [rest,dst] at he
      simp only [Part.ok,dst] at ok
      obtain ⟨_,_,lt,_,rfl⟩ := mem_route ok he
      rw [← dst]
      exact node_covered interior dst (Nat.le_of_lt lt)

theorem toll_sum (p : Nat) (C : Layout A) (a : Part A) (ok : a.ok C) :
    p + ((draw C a).map (fun e => toll p (text e))).sum = fee p a := by
  have zero (m : A) (z : Nat) (η u : Word) :
      ((route C m z η u).map (fun e => toll p (text e))).sum = 0 := by
    induction u with
    | nil => rfl
    | cons c u ih => simp [route,ih]
  cases dst : a.dst with
  | own =>
    simp only [Part.ok,dst] at ok
    simp [draw,rest,fee,text,head,aim,dst,Part.word,ok]
  | link m z η =>
    have letter : text (head C a) = [a.first] := by
      simp only [text,head,aim,dst]; cases a.body <;> rfl
    simp [draw,rest,dst,fee,zero,letter]

theorem due (p : Nat) (ok : ∀ a ∈ bs, a.ok C) :
    p*bs.length + ((expand C bs).map (fun e => toll p (text e))).sum = price p bs := by
  induction bs with
  | nil => simp [price,expand]
  | cons a bs ih =>
    have left := toll_sum p C a (ok _ List.mem_cons_self)
    have right := ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))
    rw [List.length_cons,Nat.mul_succ,expand_cons,List.map_append,List.sum_append,price_cons]
    omega

theorem paid {D : Setup (Point A)} {es : Arrows A}
    (pay : ∀ e ∈ es, p*(D e).budget ≤ toll p (text e)) :
    p*expense es D ≤ (es.map (fun e => toll p (text e))).sum := by
  induction es with
  | nil => simp [expense]
  | cons e es ih =>
    have top := pay _ List.mem_cons_self
    have sub := ih (fun _ h => pay _ (List.mem_cons_of_mem _ h))
    change p*((D e).budget+expense es D) ≤ toll p (text e)+_
    rw [Nat.mul_add]
    exact Nat.add_le_add top sub

theorem charged_separation [DecidableEq A] (hp : 0 < p)
    (chain : Chain C g bs h) (src : (bs.map Part.src).Nodup)
    (dst : (bs.map Part.dst).Nodup) (cover : ∀ a ∈ bs, Internal C L a)
    (size : p*(1+L.length)+price p bs ≤ p*n) : Separates n (printed bs) := by
  let pool := door g :: (bs.map (fun a => door a.dst) ++ L)
  have pay : ∀ e ∈ expand C bs, e.dst ∈ pool := by
    intro e he
    obtain ⟨a,ha,inA⟩ := List.mem_flatMap.mp he
    apply List.mem_cons_of_mem
    rcases part_covered (chain.all _ ha) (cover _ ha) inA with h|h
    · exact List.mem_append_right _ h
    · rw [h]
      exact List.mem_append_left _ (List.mem_map_of_mem ha)
  obtain ⟨D,record⟩ := Classical.axiomOfChoice (available_device (A:=A) p)
  apply gate_separation (D:=D) chain src dst pay List.mem_cons_self
    (fun e _ => (record e).1) (fun e _ => (record e).2.1)
    (fun e _ => (record e).2.2.1)
  have upper : p*expense (expand C bs) D ≤ _ := paid (fun e _ => (record e).2.2.2)
  have eq := due p chain.all
  apply Nat.le_of_mul_le_mul_left _ hp
  simp only [pool,List.length_cons,List.length_append,List.length_map,Nat.mul_add,
    Nat.mul_one] at size ⊢
  omega

#print axioms charged_separation
end MatrixWords.Binary
