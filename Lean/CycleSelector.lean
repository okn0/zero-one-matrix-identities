import IntegerExtrapolation

/-!
On lists of fewer than p passages, the periodic delta may be
substituted in every factor simultaneously, with fewer than p cycles
in each unsigned test. A single integer combination works on all
such lists, including lists with repeated exponents.
-/
namespace MatrixWords.Binary

variable {A B : Type} {d m n p H r h margin : Nat}
  {F G : (A → Int) → B → Int} {l : List Nat}

theorem Degree.add (hf : Degree d F) (hg : Degree d G) :
    Degree d (fun x => plus (F x) (G x)) := by
  induction d generalizing F G with
  | zero =>
    intro x
    dsimp only; rw [hf x,hg x]; funext i; simp [plus,originVec]
  | succ d ih =>
    intro e
    have eq : diff (fun x => plus (F x) (G x)) e =
        fun x => plus (diff F e x) (diff G e x) := by
      funext x i; simp only [diff,plus,minus]; omega
    rw [eq]
    exact ih (hf e) (hg e)

theorem Degree.scale (hf : Degree d F) (c : Int) :
    Degree d (fun x i => c * F x i) := by
  induction d generalizing F with
  | zero =>
    intro x; dsimp only; rw [hf x]; funext i; simp [originVec]
  | succ d ih =>
    intro e
    have eq : diff (fun x i => c * F x i) e = fun x i => c * diff F e x i := by
      funext x i; simp [diff,minus,Int.mul_sub]
    rw [eq]
    exact ih (hf e)

theorem Degree.shift (hf : Degree d F) (e : A → Int) :
    Degree d (fun x => F (plus x e)) := by
  induction d generalizing F with
  | zero => exact fun _ => hf _
  | succ d ih =>
    intro z
    have eq : diff (fun x => F (plus x e)) z = fun x => diff F z (plus x e) := by
      funext x
      have same : plus (plus x z) e = plus (plus x e) z := by
        funext i; unfold plus; omega
      simp only [diff,same]
    rw [eq]
    exact ih (hf z)

theorem Degree.times_var (hf : Degree d F) (a : A) :
    Degree (d+1) (fun x i => x a * F x i) := by
  induction d generalizing F with
  | zero =>
    intro e x
    funext i
    simp only [diff,minus,hf x,hf (plus x e),originVec,Int.mul_zero,Int.sub_zero]
  | succ d ih =>
    intro e
    have eq : diff (fun x i => x a * F x i) e =
        fun x => plus (fun i => e a * F (plus x e) i)
                      (fun i => x a * diff F e x i) := by
      funext x i
      simp only [diff,minus,plus]
      grind
    rw [eq]
    exact ((hf.shift e).scale (e a)).add (ih (hf e))

theorem degree_zero (d : Nat) : Degree (A:=A) d (fun _ => originVec B) := by
  induction d with
  | zero => exact fun _ => rfl
  | succ d ih =>
    intro e
    have eq : diff (fun _ : A → Int => originVec B) e = fun _ => originVec B := by
      funext x i; simp [diff,originVec,minus]
    rw [eq]
    exact ih

theorem degree_const (d : Nat) (f : B → Int) :
    Degree (A:=A) (d+1) (fun _ => f) := by
  intro e
  have eq : diff (fun _ : A → Int => f) e = fun _ => originVec B := by
    funext x i; simp [diff,originVec,minus]
  rw [eq]
  exact degree_zero _

theorem degree_rows
    (each : ∀ i, Degree d (fun x (_ : Unit) => F x i)) : Degree d F := by
  induction d generalizing F with
  | zero =>
    intro x
    funext i
    exact congrFun (each i x) ()
  | succ d ih =>
    intro e
    apply ih
    exact fun i => each i e

theorem degree_mon (short : l.length < p) :
    Degree p (fun (x : Nat → Int) (_ : Unit) => mon x l) := by
  induction l generalizing p with
  | nil =>
    cases p with
    | zero => omega
    | succ p => exact degree_const p _
  | cons a l ih =>
    cases p with
    | zero => omega
    | succ p =>
      rw [List.length_cons] at short
      exact (ih (p:=p) (by omega)).times_var a

abbrev Short (p : Nat) := {l : List Nat // l.length < p}
def moments (p : Nat) (x : Nat → Int) (l : Short p) := mon x l.val

theorem degree_moments (p : Nat) : Degree p (moments p) :=
  degree_rows (fun i => degree_mon i.property)

abbrev Periodic (cap : Nat) := {z : Nat × Nat // 0 < z.1 ∧ z.1 ≤ cap}
def action {cap : Nat} (d : Periodic cap) := pulse d.val.1 d.val.2

def Trials (p cap : Nat) (f : Short p → Int) : Prop :=
  ∃ l : List (Periodic cap), l.length < p ∧ f = moments p (series action l)

theorem periodic_span (H n m : Nat) (pos : 0 < H) :
    Span (Atom (action (cap:=H+n))) (comb H n m) := by
  induction n generalizing H m with
  | zero => exact .basic ⟨⟨(H,m),pos,Nat.le_refl _⟩,rfl⟩
  | succ n ih =>
    have eq : comb H (n+1) m =
        minus (comb H n m) (comb (H+1) n (m+(n+1))) := by
      funext r
      unfold comb minus
      rw [alt]
      congr 1
      apply alt_congr
      intro j _ u _
      rw [show H+(j+1)=H+1+j by omega,show m+(u+(n+1))=m+(n+1)+u by omega]
    rw [eq]
    refine .sub ?_ ?_
    · apply Span.map (T:=Atom (action (cap:=H+n))) (L:=id) rfl (fun _ _ => rfl) _ (ih H m pos)
      rintro _ ⟨⟨⟨d,v⟩,lt,le⟩,rfl⟩
      exact .basic ⟨⟨(d,v),lt,Nat.le_trans le (by omega)⟩,rfl⟩
    · rw [show H+(n+1) = H+1+n by omega]
      exact ih (H+1) (m+(n+1)) (by omega)

def fullTrial (p cap : Nat) (f : List Nat → Int) : Prop :=
  ∃ l : List (Periodic cap), l.length < p ∧ f = mon (series action l)

theorem extend_trial {cap : Nat} {f : Short p → Int} (h : Span (Trials p cap) f) :
    ∃ g, Span (fullTrial p cap) g ∧ ∀ l : Short p, g l.val = f l := by
  induction h with
  | zero => exact ⟨_,.zero,fun _ => rfl⟩
  | basic he =>
    obtain ⟨l,hl,rfl⟩ := he
    exact ⟨_,.basic ⟨l,hl,rfl⟩,fun _ => rfl⟩
  | sub _ _ ia ib =>
    obtain ⟨g,hg,ea⟩ := ia
    obtain ⟨f,hf,eb⟩ := ib
    exact ⟨_,hg.sub hf,fun l => by unfold minus; rw [ea l,eb l]⟩

theorem integer_moments (hp : 0 < p) (pos : 0 < H) (n m : Nat) :
    ∃ g, Span (fullTrial p (H+n)) g ∧ ∀ l : List Nat, l.length < p →
      g l = mon (comb H n m) l - mon (originVec Nat) l := by
  have test := extrapolate (S:=Trials p (H+n)) (degree_moments p)
    (fun l hl => .basic ⟨l,hl,rfl⟩) (periodic_span H n m pos)
  have base : Span (Trials p (H+n)) (moments p (originVec Nat)) :=
    .basic ⟨[],hp,rfl⟩
  obtain ⟨g,hg,eq⟩ := extend_trial (test.sub base)
  exact ⟨g,hg,fun l hl => eq ⟨l,hl⟩⟩

def bill (margin h : Nat) (l : List Nat) := l.length*margin + l.sum*h

/-- Only the original spelling survives if the total local length is
at most the original length. No restriction on longer products. -/
theorem cycle_selector (pos : 0 < H) (width : m < H*(n+1))
    (hh : 0 < h) (wide : margin + m*h < p*margin) :
    ∃ g, Span (fullTrial p (H+n)) g ∧ ∀ l, bill margin h l ≤ margin + m*h →
      g l = if l = [m] then 1 else 0 := by
  have hp : 0 < p := by
    by_cases z : p=0
    · simp [z] at wide
    · omega
  have pay : 0 < margin := by
    by_cases z : margin=0
    · simp [z] at wide
    · omega
  obtain ⟨g,hg,eq⟩ := integer_moments hp pos n m
  refine ⟨g,hg,?_⟩
  intro l cost
  unfold bill at cost
  have lt : l.length < p :=
    Nat.lt_of_mul_lt_mul_right (by omega : l.length*margin < p*margin)
  rw [eq _ lt]
  cases l with
  | nil => simp [mon]
  | cons r l =>
    rw [List.length_cons,Nat.succ_mul,List.sum_cons,Nat.add_mul] at cost
    have le : r ≤ m := Nat.le_of_mul_le_mul_right (by omega) hh
    rw [mon,comb_exact width le,mon]
    by_cases same : r = m
    · subst r
      have zero := Nat.le_of_mul_le_mul_right
        (by omega : l.length*margin ≤ 0*margin) pay
      have nil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero zero)
      subst l
      simp [mon,originVec]
    · simp [same,originVec]

#print axioms degree_moments
#print axioms periodic_span
#print axioms integer_moments
#print axioms cycle_selector
end MatrixWords.Binary
