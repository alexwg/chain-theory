import ChainTheory.Lines

/- ChainTheory.Rules: Part S, what a rule for the operators (`letter` in the names here) of an end can be, at every dimension.
   Checks Sec. S41 (Inputs, Lemma "All or none"). -/

set_option autoImplicit false

namespace ChainTheory
namespace Rules

open Lean.Grind

variable {K : Type} [CommRing K]

/-! ## Finite sums -/

def sum : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => f 0 + sum n (fun i => f i.succ)

theorem sum_zero : ∀ n, sum n (fun _ => (0 : K)) = 0
  | 0 => rfl
  | n + 1 => by simp only [sum, sum_zero n]; grind
theorem sum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) : sum n f = sum n g := by rw [funext h]
theorem sum_add : ∀ (n : Nat) (f g : Fin n → K), sum n (fun i => f i + g i) = sum n f + sum n g
  | 0, _, _ => by simp only [sum]; grind
  | n + 1, f, g => by simp only [sum, sum_add n]; grind
theorem sum_mul : ∀ (n : Nat) (c : K) (f : Fin n → K), sum n (fun i => c * f i) = c * sum n f
  | 0, _, _ => by simp only [sum]; grind
  | n + 1, c, f => by simp only [sum, sum_mul n]; grind
theorem sum_comm : ∀ (n m : Nat) (f : Fin n → Fin m → K),
    sum n (fun i => sum m (fun j => f i j)) = sum m (fun j => sum n (fun i => f i j))
  | 0, m, _ => by simp only [sum, sum_zero]
  | n + 1, m, f => by simp only [sum, sum_comm n m, sum_add]
/-- The number n in K. -/
def num : Nat → K
  | 0 => 0
  | n + 1 => num n + 1
theorem sum_const : ∀ (n : Nat) (c : K), sum n (fun _ => c) = num n * c
  | 0, c => by simp only [sum, num]; grind
  | n + 1, c => by simp only [sum, num, sum_const n]; grind
/-- A sum with one term that is not zero. -/
theorem sum_one : ∀ (n : Nat) (a : Fin n) (f : Fin n → K), (∀ i, i ≠ a → f i = 0) → sum n f = f a
  | 0, a, _, _ => a.elim0
  | n + 1, a, f, h => by
    induction a using Fin.cases with
    | zero =>
      simp only [sum]
      rw [sum_congr (fun i => h i.succ (Fin.succ_ne_zero i)), sum_zero]; grind
    | succ a =>
      simp only [sum]
      rw [h 0 (fun e => Fin.succ_ne_zero a e.symm), sum_one n a (fun i => f i.succ)
        (fun i hi => h i.succ (fun e => hi (Fin.succ_inj.mp e)))]; grind
/-- A sum with two terms that are not zero. -/
theorem sum_two (n : Nat) (a b : Fin n) (hab : a ≠ b) (f : Fin n → K) (h : ∀ i, i ≠ a → i ≠ b → f i = 0) :
    sum n f = f a + f b := by
  have e : ∀ i, f i = (if i = a then f a else 0) + (if i = b then f b else 0) := by
    intro i
    by_cases ha : i = a
    · subst ha; simp [hab]; grind
    · by_cases hb : i = b
      · subst hb; simp [ha]; grind
      · simp [ha, hb, h i ha hb]; grind
  rw [sum_congr e, sum_add, sum_one n a, sum_one n b]
  · simp
  · intro i hi; simp [hi]
  · intro i hi; simp [hi]

/-! ## All or none (Lemma "All or none") -/

/-- A linear rule for the operators of an end of d states, by its numbers: the operator E_ij becomes the operator whose entry (k, l) is r i
j k l. -/
abbrev Rule (K : Type) (d : Nat) := Fin d → Fin d → Fin d → Fin d → K
/-- What the rule makes of an operator A. -/
def Rule.on {d : Nat} (r : Rule K d) (A : Fin d → Fin d → K) : Fin d → Fin d → K := fun k l =>
  sum d fun i => sum d fun j => A i j * r i j k l

/-- U is a change of basis, a unitary: its rows, and its columns, are orthogonal and of size one (`bar` is complex conjugation). -/
def Frame (bar : K → K) {d : Nat} (U : Fin d → Fin d → K) : Prop :=
  (∀ p q, sum d (fun x => U p x * bar (U q x)) = if p = q then 1 else 0)
    ∧ (∀ p q, sum d (fun x => U x p * bar (U x q)) = if p = q then 1 else 0)
/-- For a matrix that is its own transpose, the rows are enough. -/
theorem frame_of_rows {bar : K → K} {d : Nat} {U : Fin d → Fin d → K} (sym : ∀ p q, U p q = U q p)
    (h : ∀ p q, sum d (fun x => U p x * bar (U q x)) = if p = q then 1 else 0) : Frame bar U :=
  ⟨h, fun p q => by rw [← h p q]; exact sum_congr fun x => by rw [sym x p, sym x q]⟩

/-- The rule names no basis: turned before or after the rule, an operator E_ij becomes the same. (Entry (p, q) of U E_ij U* is U_pi bar
U_qj.) -/
def NamesNoFrame (bar : K → K) {d : Nat} (r : Rule K d) : Prop :=
  ∀ U, Frame bar U → ∀ i j k l,
    sum d (fun p => sum d fun q => U p i * bar (U q j) * r p q k l)
      = sum d (fun p => sum d fun q => U k p * r i j p q * bar (U l q))

/-- What the proof uses of the complex numbers: a unit I with I * I = -1, one half, and conjugation on them. -/
structure Numbers (K : Type) [CommRing K] where
  bar : K → K
  I : K
  h : K
  II : I * I = -1
  hh : 2 * h = 1
  bar0 : bar 0 = 0
  bar1 : bar 1 = 1
  barI : bar I = -I
  barP : bar (h * (1 + I)) = h * (1 - I)
  barM : bar (h * (1 - I)) = h * (1 + I)

section
variable (N : Numbers K) {n : Nat} (r : Rule K (n + 2))

/-- The change of basis that turns the phase of one level a. -/
def phase (a : Fin (n + 2)) : Fin (n + 2) → Fin (n + 2) → K := fun p q => if p = q then (if p = a then N.I else 1) else 0
theorem phase_frame (a : Fin (n + 2)) : Frame N.bar (phase N a) := by
  refine frame_of_rows (fun p q => ?_) ?_
  · by_cases h : p = q
    · rw [h]
    · have h' : q ≠ p := fun e => h e.symm
      simp [phase, h, h']
  intro p q
  rw [sum_one _ p]
  · by_cases h : p = q
    · subst h
      by_cases ha : p = a
      · simp [phase, ha, N.barI]; have := N.II; grind
      · simp [phase, ha, N.bar1]; grind
    · have h' : q ≠ p := fun e => h e.symm
      simp [phase, h, h', N.bar0]; grind
  · intro i hi; have : p ≠ i := fun e => hi e.symm
    simp [phase, this]; grind

theorem phase_relation (hr : NamesNoFrame N.bar r) (a i j k l : Fin (n + 2)) :
    (if i = a then N.I else 1) * N.bar (if j = a then N.I else 1) * r i j k l
      = (if k = a then N.I else 1) * r i j k l * N.bar (if l = a then N.I else 1) := by
  have h := hr _ (phase_frame N a) i j k l
  rw [sum_one _ i, sum_one _ j, sum_one _ k, sum_one _ l] at h
  · simpa [phase] using h
  · intro q hq; have : l ≠ q := fun e => hq e.symm
    simp [phase, this, N.bar0]; grind
  · intro p hp; have : k ≠ p := fun e => hp e.symm
    simp [phase, this]
    exact (sum_congr (fun _ => by grind)).trans (sum_zero _)
  · intro q hq; simp [phase, hq, N.bar0]; grind
  · intro p hp; simp [phase, hp]
    exact (sum_congr (fun _ => by grind)).trans (sum_zero _)

theorem cancel_half (M : Numbers K) {x : K} (h : 2 * x = 0) : x = 0 := by
  have e : M.h * (2 * x) = (2 * M.h) * x := by clear h; grind
  rw [h, M.hh] at e; grind

/-- An operator between two levels stays that operator. -/
theorem off_diagonal (hr : NamesNoFrame N.bar r) (i j k l : Fin (n + 2)) (hij : i ≠ j) (h : ¬ (k = i ∧ l = j)) :
    r i j k l = 0 := by
  have h1 := phase_relation N r hr i i j k l
  have h2 := phase_relation N r hr j i j k l
  have hji : j ≠ i := fun e => hij e.symm
  have hII := N.II
  apply cancel_half N
  by_cases hk : k = i <;> by_cases hl : l = i <;> by_cases hk' : k = j <;> by_cases hl' : l = j <;>
    simp [hk, hl, hk', hl', hij, hji, N.bar1, N.barI] at h1 h2 h ⊢ <;> grind

/-- An operator on the levels stays on the levels. -/
theorem diagonal (hr : NamesNoFrame N.bar r) (i k l : Fin (n + 2)) (hkl : k ≠ l) : r i i k l = 0 := by
  have h1 := phase_relation N r hr k i i k l
  have hlk : l ≠ k := fun e => hkl e.symm
  have hII := N.II
  apply cancel_half N
  by_cases hi : i = k <;> simp [hi, hlk, N.bar1, N.barI] at h1 ⊢ <;> grind

/-- The exchange of two levels x and y. -/
def tr2 (x y i : Fin (n + 2)) : Fin (n + 2) := if i = x then y else if i = y then x else i
theorem tr2_invol (x y i : Fin (n + 2)) : tr2 x y (tr2 x y i) = i := by
  simp only [tr2]; repeat' split
  all_goals simp_all
def exch (x y : Fin (n + 2)) : Fin (n + 2) → Fin (n + 2) → K := fun p q => if p = tr2 x y q then 1 else 0
theorem exch_eq (x y p q : Fin (n + 2)) : (exch x y p q : K) = if q = tr2 x y p then 1 else 0 := by
  have : p = tr2 x y q ↔ q = tr2 x y p :=
    ⟨fun h => by rw [h, tr2_invol], fun h => by rw [h, tr2_invol]⟩
  simp only [exch, this]
theorem exch_frame (x y : Fin (n + 2)) : Frame N.bar (exch x y) := by
  refine frame_of_rows (fun p q => by rw [exch_eq]; rfl) ?_
  intro p q
  rw [sum_one _ (tr2 x y p)]
  · have : (tr2 x y p = tr2 x y q) ↔ p = q :=
      ⟨fun h => by rw [← tr2_invol x y p, h, tr2_invol], fun h => by rw [h]⟩
    simp only [exch_eq, this]
    by_cases h : p = q <;> simp [h, N.bar0, N.bar1] <;> grind
  · intro i hi; simp only [exch_eq]; simp [hi]; grind

theorem exch_relation (hr : NamesNoFrame N.bar r) (x y i j k l : Fin (n + 2)) :
    r i j k l = r (tr2 x y i) (tr2 x y j) (tr2 x y k) (tr2 x y l) := by
  have h := hr _ (exch_frame N x y) i j (tr2 x y k) (tr2 x y l)
  rw [sum_one _ (tr2 x y i), sum_one _ (tr2 x y j), sum_one _ k, sum_one _ l] at h
  · simp [exch, N.bar1] at h; grind
  · intro q hq; simp only [exch_eq]; simp [tr2_invol, hq, N.bar0]; grind
  · intro p hp; simp only [exch_eq]; simp [tr2_invol, hp]
    exact (sum_congr (fun _ => by grind)).trans (sum_zero _)
  · intro q hq; simp [exch, hq, N.bar0]; grind
  · intro p hp; simp [exch, hp]
    exact (sum_congr (fun _ => by grind)).trans (sum_zero _)

theorem two_levels (hr : NamesNoFrame N.bar r) (i j : Fin (n + 2)) (hij : i ≠ j) :
    r i j i j = r 0 1 0 1 ∧ r i i j j = r 0 0 1 1 := by
  have h01 : (1 : Fin (n + 2)) ≠ 0 := by simp [Fin.ext_iff]
  have a : tr2 i 0 i = (0 : Fin (n + 2)) := by simp [tr2]
  have hj0 : tr2 i 0 j ≠ 0 := by
    intro e; have := congrArg (tr2 i 0) (e.trans a.symm)
    rw [tr2_invol, tr2_invol] at this; exact hij this.symm
  have b : tr2 (tr2 i 0 j) 1 0 = 0 := by
    have h1 : (0 : Fin (n + 2)) ≠ tr2 i 0 j := fun e => hj0 e.symm
    have h2 : (0 : Fin (n + 2)) ≠ 1 := fun e => h01 e.symm
    simp [tr2, h2] at *
    grind
  have c : tr2 (tr2 i 0 j) 1 (tr2 i 0 j) = 1 := by simp [tr2]
  constructor
  · rw [exch_relation N r hr i 0 i j i j, a, exch_relation N r hr (tr2 i 0 j) 1 0 _ 0 _, b, c]
  · rw [exch_relation N r hr i 0 i i j j, a, exch_relation N r hr (tr2 i 0 j) 1 0 0 _ _, b, c]

theorem one_level (hr : NamesNoFrame N.bar r) (i : Fin (n + 2)) : r i i i i = r 0 0 0 0 := by
  have a : tr2 i 0 i = (0 : Fin (n + 2)) := by simp [tr2]
  rw [exch_relation N r hr i 0 i i i i, a]

/-- A change of basis that mixes the levels 0 and 1: [[p, m], [m, p]] with p = (1 + I)/2, m = (1 - I)/2, and one on the others. -/
def mix : Fin (n + 2) → Fin (n + 2) → K := fun p q =>
  if p = 0 ∧ q = 0 ∨ p = 1 ∧ q = 1 then N.h * (1 + N.I)
  else if p = 0 ∧ q = 1 ∨ p = 1 ∧ q = 0 then N.h * (1 - N.I)
  else if p = q then 1 else 0

theorem mix_frame : Frame N.bar (mix N : Fin (n + 2) → Fin (n + 2) → K) := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp [Fin.ext_iff]
  have h10 : (1 : Fin (n + 2)) ≠ 0 := fun e => h01 e.symm
  have hII := N.II
  have hh := N.hh
  refine frame_of_rows (fun p q => ?_) ?_
  · by_cases h : p = q
    · rw [h]
    · have h' : q ≠ p := fun e => h e.symm
      simp only [mix, h, h', ite_false, and_comm, or_comm]
  intro p q
  by_cases hp : p = 0 ∨ p = 1
  · rw [sum_two _ 0 1 h01]
    · rcases hp with hp | hp <;> subst hp <;> by_cases hq0 : q = 0 <;> by_cases hq1 : q = 1 <;>
        simp_all [mix, N.bar0, N.barP, N.barM] <;> grind
    · intro i h0 h1; rcases hp with hp | hp <;> subst hp <;>
        simp [mix, h0, h1, h01, h10, Ne.symm h0, Ne.symm h1] <;> grind
  · have hp0 : p ≠ 0 := fun e => hp (Or.inl e)
    have hp1 : p ≠ 1 := fun e => hp (Or.inr e)
    rw [sum_one _ p]
    · by_cases hq : p = q
      · subst hq; simp [mix, hp0, hp1, N.bar1]; grind
      · have hq' : q ≠ p := fun e => hq e.symm
        simp [mix, hp0, hp1, hq, hq', N.bar0]; grind
    · intro i hi; have : p ≠ i := fun e => hi e.symm
      simp [mix, hp0, hp1, this]; grind

theorem mix_relation (hr : NamesNoFrame N.bar r) : r 0 0 0 0 = r 0 0 1 1 + r 0 1 0 1 := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp [Fin.ext_iff]
  have h10 : (1 : Fin (n + 2)) ≠ 0 := fun e => h01 e.symm
  have h := hr _ (mix_frame N) 0 1 0 0
  have z1 : r 0 1 0 0 = 0 := off_diagonal N r hr 0 1 0 0 h01 (by simp [h01])
  have z2 : r 1 0 0 0 = 0 := off_diagonal N r hr 1 0 0 0 h10 (by simp [h01])
  have z3 : r 0 1 1 1 = 0 := off_diagonal N r hr 0 1 1 1 h01 (by simp [h10])
  have z4 : r 0 1 1 0 = 0 := off_diagonal N r hr 0 1 1 0 h01 (by simp [h10])
  have b := (two_levels N r hr 1 0 h10).2
  have hII := N.II
  have hh := N.hh
  have hm : ∀ i : Fin (n + 2), i ≠ 0 → i ≠ 1 → mix N i 0 = (0 : K) ∧ mix N i 1 = (0 : K) ∧ mix N 0 i = (0 : K) := by
    intro i h0 h1
    have h0' : (0 : Fin (n + 2)) ≠ i := fun e => h0 e.symm
    simp [mix, h0, h1, h0', h01, h10]
  rw [sum_two _ 0 1 h01, sum_two _ 0 1 h01, sum_two _ 0 1 h01, sum_two _ 0 1 h01, sum_two _ 0 1 h01,
    sum_two _ 0 1 h01, z1, z2, z3, z4, b] at h
  · simp [mix, h01, h10, N.barP, N.barM] at h
    grind
  all_goals intro i h0 h1
  · rw [(hm i h0 h1).2.2, N.bar0]; grind
  · rw [(hm i h0 h1).2.2, N.bar0]; grind
  · simp only [(hm i h0 h1).2.2]
    exact (sum_congr (fun _ => by grind)).trans (sum_zero _)
  · rw [(hm i h0 h1).2.1, N.bar0]; grind
  · rw [(hm i h0 h1).2.1, N.bar0]; grind
  · simp only [(hm i h0 h1).1]
    exact (sum_congr (fun _ => by grind)).trans (sum_zero _)

/-- Schur's lemma for the operators of an end, for every d from 2 on: a linear rule that names no basis multiplies every operator by one
number s and adds b times its trace. -/
theorem rule_form (hr : NamesNoFrame N.bar r) (i j k l : Fin (n + 2)) :
    r i j k l = (if i = k ∧ j = l then r 0 1 0 1 else 0) + (if i = j ∧ k = l then r 0 0 1 1 else 0) := by
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = l
    · subst hkl
      by_cases hik : i = k
      · subst hik; rw [one_level N r hr, mix_relation N r hr]; simp; grind
      · rw [(two_levels N r hr i k hik).2]; simp [hik]; grind
    · rw [diagonal N r hr i k l hkl]
      have : ¬ (i = k ∧ i = l) := fun h => hkl (h.1.symm.trans h.2)
      simp [hkl, this]; grind
  · by_cases h : k = i ∧ l = j
    · obtain ⟨h1, h2⟩ := h; subst h1; subst h2
      rw [(two_levels N r hr k l hij).1]; simp [hij]; grind
    · rw [off_diagonal N r hr i j k l hij h]
      have : ¬ (i = k ∧ j = l) := fun e => h ⟨e.1.symm, e.2.symm⟩
      simp [hij, this]; grind

/-- What the rule makes of any operator A: s A + b Tr A. -/
theorem rule_on (hr : NamesNoFrame N.bar r) (A : Fin (n + 2) → Fin (n + 2) → K) (k l : Fin (n + 2)) :
    r.on A k l = r 0 1 0 1 * A k l + (if k = l then r 0 0 1 1 * sum _ (fun i => A i i) else 0) := by
  have h1 : r.on A k l = sum _ fun i => sum _ fun j =>
      (A i j * (if i = k ∧ j = l then r 0 1 0 1 else 0)) + (A i j * (if i = j ∧ k = l then r 0 0 1 1 else 0)) := by
    unfold Rule.on
    exact sum_congr fun i => sum_congr fun j => by rw [rule_form N r hr i j k l]; grind
  rw [h1]; simp only [sum_add]
  congr 1
  · rw [sum_one _ k, sum_one _ l]
    · simp; grind
    · intro j hj; simp [hj]; grind
    · intro i hi; simp [hi]; exact (sum_congr (fun _ => by grind)).trans (sum_zero _)
  · by_cases hkl : k = l
    · subst hkl; simp only [and_true, ite_true]
      rw [← sum_mul]
      apply sum_congr; intro i
      rw [sum_one _ i]
      · simp; grind
      · intro j hj; have : i ≠ j := fun e => hj e.symm
        simp [this]; grind
    · simp [hkl]
      exact (sum_congr (fun _ => (sum_congr (fun _ => by grind)).trans (sum_zero _))).trans (sum_zero _)

/-- Lemma "All or none" (i), for every d from 2 on: a linear rule that names no basis, keeps the numbers among the operators, and says the
same when asked twice keeps every operator as it is, or keeps of each operator only its number Tr A / d. That it keeps products is not
needed. (`dom` and `char` hold for the complex numbers.) -/
theorem all_or_none (hr : NamesNoFrame N.bar r)
    (dom : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0) (char : ∀ b : K, num (n + 2) * b = 0 → b = 0)
    (one : ∀ k l, r.on (fun i j => if i = j then 1 else 0) k l = if k = l then 1 else 0)
    (twice : ∀ A k l, r.on (r.on A) k l = r.on A k l) :
    (∀ A k l, r.on A k l = A k l)
      ∨ (∀ A k l, num (n + 2) * r.on A k l = if k = l then sum _ (fun i => A i i) else 0) := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp [Fin.ext_iff]
  have hsum : sum (n + 2) (fun i : Fin (n + 2) => if i = i then (1 : K) else 0) = num (n + 2) := by
    rw [sum_congr (g := fun _ => (1 : K)) (fun i => by simp), sum_const]; grind
  have h1 := one 0 0
  rw [rule_on N r hr, hsum] at h1
  simp at h1
  -- the rule asked twice of the operator E_01
  have h2 := twice (fun i j => if i = 0 ∧ j = 1 then 1 else 0) 0 1
  rw [rule_on N r hr, rule_on N r hr] at h2
  simp [h01] at h2
  have h3 : r 0 1 0 1 * (r 0 1 0 1 - 1) = 0 := by grind
  rcases dom _ _ h3 with hs | hs
  · right; intro A k l; rw [rule_on N r hr, hs]
    by_cases hkl : k = l
    · simp only [hkl, ite_true]; rw [hs] at h1; grind
    · simp [hkl]; grind
  · left; intro A k l; rw [rule_on N r hr]
    have hs' : r 0 1 0 1 = 1 := by grind
    have hb : r 0 0 1 1 = 0 := char _ (by rw [hs'] at h1; grind)
    rw [hs', hb]; by_cases hkl : k = l <;> simp [hkl] <;> grind

/-- The other way round: both rules, and every mixture s A + b Tr A of them, name no basis, so the hypotheses can be met. -/
theorem both_rules (s b : K) (d : Nat) (bar : K → K) :
    NamesNoFrame bar (fun i j k l : Fin d => (if i = k ∧ j = l then s else 0) + (if i = j ∧ k = l then b else 0)) := by
  intro U hU i j k l
  have hL : sum d (fun p => sum d fun q => U p i * bar (U q j) * ((if p = k ∧ q = l then s else 0) + (if p = q ∧ k = l then b else 0)))
      = U k i * bar (U l j) * s + (if k = l then b * sum d (fun p => U p i * bar (U p j)) else 0) := by
    have e : ∀ p, sum d (fun q => U p i * bar (U q j) * ((if p = k ∧ q = l then s else 0) + (if p = q ∧ k = l then b else 0)))
        = (if p = k then U p i * bar (U l j) * s else 0) + (if k = l then b * (U p i * bar (U p j)) else 0) := by
      intro p
      have e1 : ∀ q, U p i * bar (U q j) * ((if p = k ∧ q = l then s else 0) + (if p = q ∧ k = l then b else 0))
          = (if q = l then (if p = k then U p i * bar (U q j) * s else 0) else 0)
            + (if q = p then (if k = l then U p i * bar (U q j) * b else 0) else 0) := by
        intro q
        by_cases h1 : p = k <;> by_cases h2 : q = l <;> by_cases h3 : q = p <;> by_cases h4 : k = l <;> simp_all <;> grind
      rw [sum_congr e1, sum_add, sum_one _ l _ (fun q hq => by simp [hq]), sum_one _ p _ (fun q hq => by simp [hq])]
      by_cases h1 : p = k <;> by_cases h4 : k = l <;> simp [h1, h4] <;> grind
    rw [sum_congr e, sum_add, sum_one _ k _ (fun p hp => by simp [hp])]
    by_cases h4 : k = l <;> simp [h4, sum_mul, sum_zero]
  have hR : sum d (fun p => sum d fun q => U k p * ((if i = p ∧ j = q then s else 0) + (if i = j ∧ p = q then b else 0)) * bar (U l q))
      = U k i * bar (U l j) * s + (if i = j then b * sum d (fun p => U k p * bar (U l p)) else 0) := by
    have e : ∀ p, sum d (fun q => U k p * ((if i = p ∧ j = q then s else 0) + (if i = j ∧ p = q then b else 0)) * bar (U l q))
        = (if p = i then U k p * bar (U l j) * s else 0) + (if i = j then b * (U k p * bar (U l p)) else 0) := by
      intro p
      have e1 : ∀ q, U k p * ((if i = p ∧ j = q then s else 0) + (if i = j ∧ p = q then b else 0)) * bar (U l q)
          = (if q = j then (if p = i then U k p * bar (U l q) * s else 0) else 0)
            + (if q = p then (if i = j then U k p * bar (U l q) * b else 0) else 0) := by
        intro q
        by_cases h1 : p = i <;> by_cases h2 : q = j <;> by_cases h3 : q = p <;> by_cases h4 : i = j <;> simp_all <;> grind
      rw [sum_congr e1, sum_add, sum_one _ j _ (fun q hq => by simp [hq]), sum_one _ p _ (fun q hq => by simp [hq])]
      by_cases h1 : p = i <;> by_cases h4 : i = j <;> simp [h1, h4] <;> grind
    rw [sum_congr e, sum_add, sum_one _ i _ (fun p hp => by simp [hp])]
    by_cases h4 : i = j <;> simp [h4, sum_mul, sum_zero]
  rw [hL, hR, hU.2 i j, hU.1 k l]
  by_cases h1 : k = l <;> by_cases h2 : i = j <;> simp [h1, h2] <;> grind

/-- Lemma "All or none" (ii): an operator at one end of a pair is its transpose at the other, so the rule there is `flipped`. It keeps all
operators, or the numbers alone, as the rule at the first end does. -/
def flipped {d : Nat} (r : Rule K d) (A : Fin d → Fin d → K) : Fin d → Fin d → K := fun k l => r.on (fun i j => A j i) l k
theorem other_end {d : Nat} (r : Rule K d) :
    ((∀ A k l, r.on A k l = A k l) → ∀ A k l, flipped r A k l = A k l)
    ∧ (∀ c : K, (∀ A k l, c * r.on A k l = if k = l then sum d (fun i => A i i) else 0) →
        ∀ A k l, c * flipped r A k l = if k = l then sum d (fun i => A i i) else 0) := by
  constructor
  · intro h A k l; exact h _ _ _
  · intro c h A k l; rw [flipped, h]
    by_cases e : k = l
    · simp [e]
    · have : l ≠ k := fun x => e x.symm
      simp [e, this]

/-- Lemma "All or none" (iii): an operator without a trace, so a direction J, comes out as s J, and the difference of two orders, taken
between what the rule leaves of A and of B, as s^2 (AB - BA). -/
theorem directions_and_orders (hr : NamesNoFrame N.bar r) (A B : Fin (n + 2) → Fin (n + 2) → K) (k l : Fin (n + 2)) :
    (sum _ (fun i => A i i) = 0 → r.on A k l = r 0 1 0 1 * A k l) ∧
    sum _ (fun x => r.on A k x * r.on B x l) - sum _ (fun x => r.on B k x * r.on A x l)
      = r 0 1 0 1 * r 0 1 0 1 * (sum _ (fun x => A k x * B x l) - sum _ (fun x => B k x * A x l)) := by
  constructor
  · intro h; rw [rule_on N r hr, h]; by_cases hkl : k = l <;> simp [hkl] <;> grind
  · generalize hs : r 0 1 0 1 = s
    have prod : ∀ A B : Fin (n + 2) → Fin (n + 2) → K, sum _ (fun x => r.on A k x * r.on B x l)
        = s * s * sum _ (fun x => A k x * B x l) + s * A k l * (r 0 0 1 1 * sum _ (fun i => B i i))
          + s * B k l * (r 0 0 1 1 * sum _ (fun i => A i i))
          + (if k = l then (r 0 0 1 1 * sum _ (fun i => A i i)) * (r 0 0 1 1 * sum _ (fun i => B i i)) else 0) := by
      intro A B
      generalize ha : r 0 0 1 1 * sum _ (fun i => A i i) = ta
      generalize hb : r 0 0 1 1 * sum _ (fun i => B i i) = tb
      have e : ∀ x, r.on A k x * r.on B x l = s * s * (A k x * B x l) + s * tb * (if x = l then A k x else 0)
          + s * ta * (if k = x then B x l else 0) + (if k = x then (if x = l then ta * tb else 0) else 0) := by
        intro x; rw [rule_on N r hr, rule_on N r hr, hs, ha, hb]
        by_cases h1 : k = x <;> by_cases h2 : x = l <;> simp [h1, h2] <;> grind
      rw [sum_congr e]; simp only [sum_add, sum_mul]
      rw [sum_one _ l (fun x => if x = l then A k x else 0) (fun i hi => by simp [hi]),
        sum_one _ k (fun x => if k = x then B x l else 0) (fun i hi => ite_eq_right_iff.mpr fun e => absurd e.symm hi),
        sum_one _ k (fun x => if k = x then (if x = l then ta * tb else 0) else 0)
          (fun i hi => ite_eq_right_iff.mpr fun e => absurd e.symm hi)]
      simp; grind
    rw [prod A B, prod B A]
    by_cases hkl : k = l <;> simp [hkl] <;> grind
end

end Rules
end ChainTheory
