import VertexBudget

/-! From an arbitrary word to an extremal labelled record with a finite
list covering all its vertices. No oracle for identities is assumed. -/
namespace MatrixWords

variable {p q n j M Z : Nat} {clk : Clock} {F : Stock} {s w W : Word}
  {b : Piece} {e : Step Key} {bs : List Piece}

def extras (p : Nat) (a : Piece) : List (Site Key) :=
  (turn a.src a.ring).map Edge.dst ++
    match a.dst.1 with
    | .own _ _ => (forward (samples p) a).map Edge.dst
    | .share _ _ => []

def privates (p : Nat) (bs : List Piece) := bs.flatMap (extras p)

theorem extras_size (p : Nat) (b : Piece) : (extras p b).length = charge b := by
  have len := congrArg List.length (turn_letters b.src b.ring)
  simp only [Letters,List.length_map] at len
  unfold extras charge
  cases b.dst.1 <;> simp [len]

theorem privates_size (p : Nat) (bs : List Piece) : (privates p bs).length = cost bs := by
  induction bs with
  | nil => rfl
  | cons a l ih =>
    rw [cost_cons,← ih,privates,List.flatMap_cons,List.length_append,extras_size]
    rfl

theorem share_level {t : Word} (hp : 0 < p)
    (hm : mass p q F ≤ 2*M) (ha : Address p q (fresh n) F (.share W j))
    (hlen : t.length < W.length) :
    atRow (samples p) (atCut clk (.share W j)) t ∈ pool p q M (tick p F clk) := by
  have h := rank_bound (variants p W) t
  rw [variants_length] at h
  exact active_in_pool hp hm ha hlen h

theorem variant_size (hp : 0 < p) (hW : 0 < W.length) (hw : occurs (variants p W) w) :
    w.length < W.length := by
  obtain ⟨v,hv,size,_⟩ := hw
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  rw [List.length_take] at size
  omega

theorem extra_or_level (hp : 0 < p) (hm : mass p q F ≤ 2*M)
    (h : Bounds p q clk (fresh n) F bs)
    (hb : b ∈ bs) (he : e ∈ draw (samples p) b) :
    e.dst ∈ extras p b ∨ e.dst ∈ pool p q M (tick p F clk) := by
  rcases List.mem_append.mp he with own | rest
  · exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨e,turn_of_turns own,rfl⟩))
  obtain ⟨clock,addr⟩ := h.ends b hb
  cases eq : b.dst.1 with
  | own =>
    left
    unfold extras
    rw [eq]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨e,rest,rfl⟩)
  | share W j =>
    right
    have mem := h.table b hb
    rw [eq] at mem clock addr
    have less := variant_size hp (W:=W) (w:=b.body) addr.2.1 mem
    rcases List.mem_cons.mp rest with rfl | ra
    · change atRow (samples p) b.dst b.body ∈ _
      rw [clock]
      exact share_level hp hm addr less
    · obtain ⟨letter,u,lt,rfl,_⟩ := mem_lane ra
      change atRow (samples p) b.dst u ∈ _
      rw [clock]
      exact share_level hp hm addr (Nat.lt_trans lt less)

theorem covered_zone (hp : 0 < p) (hm : mass p q F ≤ 2*M)
    (h : Bounds p q clk (fresh n) F bs)
    (he : e ∈ program (samples p) bs) :
    e.dst ∈ privates p bs ∨ e.dst ∈ pool p q M (tick p F clk) := by
  obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp he
  exact (extra_or_level hp hm h ha he).imp_left (fun x => List.mem_flatMap.mpr ⟨a,ha,x⟩)

def overhead (p q : Nat) := 24*p*p+fee p q

def Multi (p q M Z : Nat) (clk : Clock) (n : Nat) (s w : Word) : Prop :=
  ∃ (bs : List Piece) (z : Cut) (xs : List (Site Key)),
    Plan (finalCut n s) bs z ∧ InTable (samples p) bs ∧
    bs.flatMap Block.content = w ∧ StartsAfter clk n bs ∧
    pool p q M clk ⊆ xs ∧
    (∀ e ∈ program (samples p) bs, e.dst ∈ xs) ∧
    p*xs.length ≤ p*(pool p q M clk).length+14*w.length+Z*overhead p q

theorem multi_empty (p q M : Nat) (clk : Clock) (n : Nat) (s : Word) :
    Multi p q M 0 clk n s [] := by
  refine ⟨[],finalCut n s,pool p q M clk,.nil _,by simp [InTable],rfl,
    by simp [StartsAfter],fun _ h => h,by simp [program],?_⟩
  simp

theorem multi_step {v y : Word} (hp : 0 < p) (len : w.length ≤ M)
    (zone : Zone p q clk n s w F y bs)
    (tail : Multi p q M Z (tick p F clk) F.uid y v) :
    Multi p q M (Z+1) clk n s (w++v) := by
  obtain ⟨cs,z,xs,pl,tbl,word,fut,sub,cover,budget⟩ := tail
  have h := zone.built.bound
  have hm : mass p q F ≤ 2*M := Nat.le_trans zone.massBound (Nat.mul_le_mul_left _ len)
  refine ⟨bs++cs,z,privates p bs++xs,zone.built.plan.splice pl (h.next fut),?_,?_,?_,?_,?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h.table a ha
    · exact tbl a ha
  · rw [List.flatMap_append,zone.built.text,word]
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h.now a ha
    · exact ⟨(fut a ha).1.prev h.later.uid,(fut a ha).2.prev h.later.uid⟩
  · exact fun _ hv => List.mem_append_right _ (sub (pool_grows p q M F clk hv))
  · intro e he
    rw [program,List.flatMap_append] at he
    rcases List.mem_append.mp he with he | he
    · exact List.mem_append.mpr ((covered_zone hp hm h he).imp_right (fun x => sub x))
    · exact List.mem_append_right _ (cover e he)
  · have hpaid := pool_paid hp q M F clk
    have feeBound := zone.fee
    have hmass := zone.massBound
    rw [List.length_append,privates_size,Nat.mul_add,List.length_append,
      Nat.succ_mul Z, Nat.mul_add 14]
    unfold overhead at budget ⊢
    omega

theorem multi_build (hp : 2 ≤ p) (hq : 0 < q) (clk : Clock) (n : Nat) (s : Word)
    (size : w.length ≤ Z*M) (hw : ∀ a ∈ w, a < q) : Multi p q M Z clk n s w := by
  induction Z generalizing w clk n s with
  | zero =>
    rw [Nat.zero_mul] at size
    rw [List.eq_nil_of_length_eq_zero (by omega : w.length = 0)]
    exact multi_empty _ _ _ _ _ _
  | succ Z ih =>
    obtain ⟨F,y,bs,zone⟩ := zone_exists (w:=w.take M) clk n s hp hq
      (fun _ h => hw _ (List.take_subset _ _ h))
    have sub : (w.drop M).length ≤ Z*M := by
      rw [List.length_drop]
      rw [Nat.succ_mul] at size
      omega
    have tail := ih (tick p F clk) F.uid y sub (fun _ h => hw _ (List.drop_subset _ _ h))
    have res := multi_step (by omega) (by rw [List.length_take]; exact Nat.min_le_left _ _) zone tail
    rwa [List.take_append_drop] at res

/-- A list containing the start and every destination. Repetitions in the
cover are allowed. This avoids needing a fixed finite ambient vertex type. -/
def Certificate (w : Word) (N : Nat) : Prop :=
  ∃ (x z : Site Key) (es : Trace Key) (vs : List (Site Key)),
    Extremal x es z ∧ Letters es = w ∧ x ∈ vs ∧
    (∀ e ∈ es, e.dst ∈ vs) ∧ vs.length ≤ N

theorem Certificate.weaken {m n : Nat} (h : Certificate w m) (le : m ≤ n) :
    Certificate w n := by
  obtain ⟨x,z,es,vs,ext,sp,ini,last,hc⟩ := h
  exact ⟨x,z,es,vs,ext,sp,ini,last,Nat.le_trans hc le⟩

/-- Explicit finite vertex estimate. It covers arbitrary words independent
of field, circuit representation, or restrictions on repetitions. -/
theorem finite_record (hp : 2 ≤ p) (hq : 0 < q)
    (size : w.length ≤ Z*M) (hw : ∀ a ∈ w, a < q) :
    ∃ N, Certificate w N ∧ p*N ≤ p+p*(2*M*fee p q)+14*w.length+Z*overhead p q := by
  obtain ⟨bs,z,xs,pl,tbl,word,_,_,cover,budget⟩ :=
    multi_build hp hq emptyClock 0 [] size hw
  let start := gate (finalCut 0 [])
  have win := joining tbl pl
  have eq := (program_word (samples p) bs).trans word
  refine ⟨xs.length+1,
    ⟨_,_,_,start::xs,win,eq,List.mem_cons_self,
       fun e he => List.mem_cons_of_mem _ (cover e he), Nat.le_refl _⟩,?_⟩
  have h := Nat.mul_le_mul_left p (pool_start p q M)
  rw [Nat.mul_succ]
  omega

#print axioms finite_record
#print axioms multi_build

end MatrixWords
