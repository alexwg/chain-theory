import ChainTheory.Rules

/- ChainTheory.Even: Part S, what every change of basis leaves alike: the pair ket, the readout, and a uniform cut (`even` in the names here).
   Checks Sec. S2 (States, Theorems "The pair ket and the amplitude level" and "The unique readout") and Sec. S27 (Gravity, Lemma "Every cut of a network is uniform"). -/

set_option autoImplicit false

namespace ChainTheory
namespace Even

open Lean.Grind
open Rules

section
variable {K : Type} [CommRing K]

/-- What a change of basis U makes of the amplitudes M of a pair, U at its ket end and the conjugate at its bra end: U M U*. -/
def turned (bar : K → K) {d : Nat} (U M : Fin d → Fin d → K) : Fin d → Fin d → K := fun i j =>
  sum d fun p => sum d fun q => U i p * M p q * bar (U j q)

variable (N : Numbers K) {n : Nat}

theorem turned_phase (M : Fin (n + 2) → Fin (n + 2) → K) (a i j : Fin (n + 2)) :
    turned N.bar (phase N a) M i j = (if i = a then N.I else 1) * M i j * N.bar (if j = a then N.I else 1) := by
  unfold turned
  rw [sum_one _ i, sum_one _ j]
  · simp [phase]
  · intro q hq; have : j ≠ q := fun e => hq e.symm
    simp [phase, this, N.bar0]; grind
  · intro p hp; have : i ≠ p := fun e => hp e.symm
    simp [phase, this]; exact (sum_congr fun _ => by grind).trans (sum_zero _)
theorem turned_exch (M : Fin (n + 2) → Fin (n + 2) → K) (x y i j : Fin (n + 2)) :
    turned N.bar (exch x y) M i j = M (tr2 x y i) (tr2 x y j) := by
  unfold turned
  rw [sum_one _ (tr2 x y i), sum_one _ (tr2 x y j)]
  · simp [exch_eq, N.bar1]; grind
  · intro q hq; simp [exch_eq, hq, N.bar0]; grind
  · intro p hp; simp [exch_eq, hp]; exact (sum_congr fun _ => by grind).trans (sum_zero _)
/-- On a diagonal, the change of basis that mixes the levels 0 and 1 turns the difference of the two into an entry off the diagonal. -/
theorem turned_mix (M : Fin (n + 2) → Fin (n + 2) → K) (off : ∀ i j, i ≠ j → M i j = 0) :
    2 * turned N.bar (mix N) M 0 1 = N.I * (M 0 0 - M 1 1) := by
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp [Fin.ext_iff]
  have h10 : (1 : Fin (n + 2)) ≠ 0 := fun e => h01 e.symm
  have hII := N.II
  have hh := N.hh
  have r0 : ∀ i : Fin (n + 2), i ≠ 0 → i ≠ 1 → mix N 0 i = (0 : K) := fun i h0 h1 => by
    have h0' : (0 : Fin (n + 2)) ≠ i := fun e => h0 e.symm
    simp [mix, h0, h1, h0', h01]
  unfold turned
  rw [sum_two _ 0 1 h01, sum_one _ 0, sum_one _ 1]
  · simp [mix, h01, h10, N.barP, N.barM]; grind
  · intro q hq; rw [off 1 q fun e => hq e.symm]; grind
  · intro q hq; rw [off 0 q fun e => hq e.symm]; grind
  · intro p h0 h1; rw [r0 p h0 h1]; exact (sum_congr fun _ => by grind).trans (sum_zero _)

/-- THEOREM "The pair ket and the amplitude level": let a state M of a pair of d = n + 2 levels, |M><M| as a projector, be left as it is by
every change of basis, as the isotropic twirl leaves it. Then it is a number times the pair ket, whose amplitudes are 1 on the diagonal and
0 off it. -/
theorem only_the_pair_ket (dom : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0) (h2 : ∀ x : K, 2 * x = 0 → x = 0)
    (mul : ∀ a b, N.bar (a * b) = N.bar a * N.bar b) (back : ∀ a, N.bar (N.bar a) = a)
    (M : Fin (n + 2) → Fin (n + 2) → K)
    (fixed : ∀ U, Frame N.bar U → ∀ i j k l, turned N.bar U M i j * N.bar (turned N.bar U M k l) = M i j * N.bar (M k l)) :
    ∀ i j, M i j = if i = j then M 0 0 else 0 := by
  have hII := N.II
  have zero : ∀ x : K, x * N.bar x = 0 → x = 0 := fun x h => by
    rcases dom _ _ h with h | h
    · exact h
    · rw [← back x, h, N.bar0]
  have l : ∀ i j : Fin (n + 2), tr2 i j i = j := fun i j => by simp [tr2]
  have m : ∀ i j : Fin (n + 2), tr2 i j j = i := fun i j => by simp only [tr2]; split <;> simp_all
  have off : ∀ i j, i ≠ j → M i j = 0 := fun i j hij => by
    have hji : j ≠ i := fun e => hij e.symm
    have a := fixed _ (phase_frame N i) i j j i
    simp only [turned_phase, ite_true, hji, ite_false, N.bar1, mul, N.barI] at a
    have b := fixed _ (exch_frame N i j) i j i j
    simp only [turned_exch, l, m] at b
    have back' := back N.I
    rw [N.barI] at back'
    have c : M i j * N.bar (M j i) = 0 := h2 _ (by grind)
    rcases dom _ _ c with h | h
    · exact h
    · exact zero _ (by rw [← b, h]; grind)
  have h01 : (0 : Fin (n + 2)) ≠ 1 := by simp [Fin.ext_iff]
  have d1 : M 0 0 = M 1 1 := by
    have a := fixed _ (mix_frame N) 0 1 0 1
    rw [off 0 1 h01] at a
    have t : turned N.bar (mix N) M 0 1 = 0 := zero _ (by rw [a]; grind)
    have b := turned_mix N M off
    rw [t] at b
    grind
  intro i j
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    by_cases h0 : i = 0
    · rw [h0]
    · by_cases h1 : i = 1
      · rw [h1, d1]
      · have f : tr2 1 i 0 = (0 : Fin (n + 2)) := by
          have : (0 : Fin (n + 2)) ≠ i := fun e => h0 e.symm
          simp [tr2, h01, this]
        have a := fixed _ (exch_frame N 1 i) 0 0 1 1
        have b := fixed _ (exch_frame N 1 i) 1 1 1 1
        simp only [turned_exch, l, f] at a b
        by_cases z : M 0 0 = 0
        · rw [z]; rw [← d1, z] at b; exact zero _ (by rw [b]; grind)
        · rcases dom (M 0 0) (N.bar (M i i) - N.bar (M 1 1)) (by grind) with q | q
          · exact absurd q z
          · rw [← back (M i i), show N.bar (M i i) = N.bar (M 1 1) by grind, back, d1]
  · rw [ite_eq_right hij, off i j hij]

/-- The pair ket is left as it is by every change of basis. -/
theorem pair_ket_kept (bar : K → K) {d : Nat} (U : Fin d → Fin d → K) (hU : Frame bar U) (i j : Fin d) :
    turned bar U (fun p q => if p = q then 1 else 0) i j = if i = j then 1 else 0 := by
  rw [← hU.1 i j]; unfold turned; refine sum_congr fun p => ?_
  rw [sum_one _ p]
  · simp; grind
  · intro q hq; have : p ≠ q := fun e => hq e.symm
    simp [this]; grind

/-- THEOREM "The unique readout": let a readout be linear in its operator, so that it is the sum of its values r i j times the entries, let
no change of basis of the readout space alter it, and let it be one at the identity. Then it is the trace over the dimension d = n + 2. -/
theorem only_the_trace (r : Fin (n + 2) → Fin (n + 2) → K) (h2 : ∀ x : K, 2 * x = 0 → x = 0)
    (alike : ∀ U, Frame N.bar U → ∀ M : Fin (n + 2) → Fin (n + 2) → K, sum _ (fun i => sum _ fun j => r i j * turned N.bar U M i j)
      = sum _ fun i => sum _ fun j => r i j * M i j)
    (one : sum _ (fun i => sum _ fun j => r i j * if i = j then 1 else 0) = 1) (M : Fin (n + 2) → Fin (n + 2) → K) :
    num (n + 2) * sum _ (fun i => sum _ fun j => r i j * M i j) = sum _ fun i => M i i := by
  have unit : ∀ (a b : Fin (n + 2)) (c : K), sum _ (fun i => sum _ fun j => r i j * if i = a ∧ j = b then c else 0) = r a b * c := fun a b c => by
    rw [sum_one _ a, sum_one _ b]
    · simp
    · intro j hj; simp [hj]; grind
    · intro i hi; simp [hi]; exact (sum_congr fun _ => by grind).trans (sum_zero _)
  have off : ∀ a b, a ≠ b → r a b = 0 := fun a b hab => by
    have h := alike _ (phase_frame N a) fun i j => if i = a ∧ j = b then 1 else 0
    have hba : b ≠ a := fun e => hab e.symm
    rw [unit, sum_congr (g := fun i => sum _ fun j => r i j * if i = a ∧ j = b then N.I else 0) fun i => sum_congr fun j => by
      rw [turned_phase]
      by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hi, hj, hba, N.bar1] <;> grind, unit] at h
    have hII := N.II
    exact h2 _ (by grind)
  have same : ∀ a, r a a = r 0 0 := fun a => by
    have h := alike _ (exch_frame N a 0) fun i j => if i = a ∧ j = a then 1 else 0
    have t : ∀ i : Fin (n + 2), tr2 a 0 i = a ↔ i = 0 := fun i => by
      constructor
      · intro e; have := congrArg (tr2 a 0) e
        rw [tr2_invol] at this; rw [this]; simp [tr2]
      · intro e; rw [e]; simp only [tr2]; split <;> simp_all
    simp only [turned_exch, t] at h
    rw [unit, unit] at h; grind
  have diag : ∀ M : Fin (n + 2) → Fin (n + 2) → K, sum _ (fun i => sum _ fun j => r i j * M i j) = r 0 0 * sum _ fun i => M i i := fun M => by
    rw [← sum_mul]; refine sum_congr fun i => ?_
    rw [sum_one _ i _ (fun j hj => by rw [off i j fun e => hj e.symm]; grind), same]
  rw [diag] at one ⊢
  rw [sum_congr (g := fun _ => 1) (fun i => by simp), sum_const] at one
  grind
end

section
variable {K : Type} [CommRing K]

/-- The amplitudes of a pair ket on the levels in S, r on each of its paired directions. -/
def pairKet {d : Nat} (r : K) (S : Fin d → Bool) : Fin d → Fin d → K := fun i j => if i = j ∧ S i = true then r else 0
/-- THEOREM "The pair ket and the amplitude level", its last clause: a find of the pair ket with the amplitude t between the pairs (a, b1)
and (b2, c), which end on one qudit, leaves the pair ket on their common support, with the amplitude t r s. At t = r = s, the root of 1/d,
this is 1/d times the pair ket. -/
theorem compose {d : Nat} (r s t : K) (S T : Fin d → Bool) (a c : Fin d) :
    sum d (fun b1 => sum d fun b2 => pairKet t (fun _ => true) b1 b2 * (pairKet r S a b1 * pairKet s T b2 c))
      = pairKet (t * r * s) (fun i => S i && T i) a c := by
  rw [sum_one _ a, sum_one _ a]
  · by_cases h : a = c <;> cases hS : S a <;> cases hT : T a <;> simp [pairKet, h, hS, hT] <;> grind
  · intro b hb; have : a ≠ b := fun e => hb e.symm
    simp [pairKet, this]; grind
  · intro b hb; have : a ≠ b := fun e => hb e.symm
    refine (sum_congr fun b2 => ?_).trans (sum_zero _)
    simp [pairKet, this]; grind
/-- The amplitudes r of the d paired directions, with d r^2 = 1, are the roots of the readouts: the readouts add up to one, and the
amplitudes to a number whose square is d, so the two sums differ for d > 1. -/
theorem amplitude_level (d : Nat) (r : K) (h : num d * (r * r) = 1) :
    sum d (fun _ => r * r) = 1 ∧ sum d (fun _ => r) * sum d (fun _ => r) = num d := by
  rw [sum_const, sum_const]; exact ⟨h, by grind⟩
end

/-! ## Every cut is uniform -/

section
variable {K : Type} [Field K]

def mulM {d : Nat} (A B : Fin d → Fin d → K) : Fin d → Fin d → K := fun i j => sum d fun k => A i k * B k j
def trM {d : Nat} (A : Fin d → Fin d → K) : K := sum d fun i => A i i
/-- The uniform state of W ways: 1 / W on each. -/
def even (W : Nat) : Fin W → Fin W → K := fun i j => if i = j then (num W)⁻¹ else 0

/-- LEMMA "Every cut of a network is uniform" (ii): on the W ways of a cut, each as likely as any other, an outcome is a projector Q. Its
chance is its number of ways, tr Q, over W, and the state that it leaves, over this chance, is Q / tr Q, so the ways left are alike
again. -/
theorem outcome_on_a_cut (W : Nat) (Q : Fin W → Fin W → K) (twice : ∀ i j, mulM Q Q i j = Q i j) (hW : num W ≠ (0 : K)) (hQ : trM Q ≠ 0) :
    trM (mulM Q (even W)) = trM Q / num W ∧
      ∀ i j, mulM (mulM Q (even W)) Q i j / trM (mulM Q (even W)) = Q i j / trM Q := by
  have e : ∀ i j, mulM Q (even W) i j = Q i j * (num W)⁻¹ := fun i j => by
    unfold mulM even; rw [sum_one _ j]
    · simp
    · intro k hk; simp [hk]; grind
  have t : trM (mulM Q (even W)) = trM Q / num W := by
    unfold trM; rw [sum_congr (g := fun i => (num W)⁻¹ * Q i i) (fun i => by rw [e]; grind), sum_mul]; grind
  refine ⟨t, fun i j => ?_⟩
  have m : mulM (mulM Q (even W)) Q i j = Q i j * (num W)⁻¹ := by
    rw [← twice i j]; unfold mulM at *
    rw [sum_congr (g := fun k => (num W)⁻¹ * (Q i k * Q k j)) (fun k => by rw [e]; grind), sum_mul]; grind
  rw [t, m]
  have : trM Q / num W ≠ 0 := by grind
  grind

/-- (i): the reduced state of W full pairs' ends on one side of a cut, whatever is there beside them in one state v, is uniform: 1 / W on
each way. -/
theorem side_of_a_cut (W n : Nat) (r : K) (hr : num W * (r * r) = 1) (bar : K → K) (br : bar r = r) (b0 : bar 0 = 0) (v : Fin n → K)
    (hv : sum n (fun k => v k * bar (v k)) = 1) (bm : ∀ a b, bar (a * b) = bar a * bar b) (i j : Fin W) :
    sum n (fun k => sum W fun y => (v k * if i = y then r else 0) * bar (v k * if j = y then r else 0)) = even W i j := by
  have hW : num W ≠ (0 : K) := fun h => by rw [h] at hr; grind
  have inner : ∀ k, sum W (fun y => (v k * if i = y then r else 0) * bar (v k * if j = y then r else 0))
      = (if i = j then r * r else 0) * (v k * bar (v k)) := fun k => by
    rw [sum_one _ i]
    · by_cases h : i = j
      · subst h; simp [bm, br]; grind
      · have h' : j ≠ i := fun e => h e.symm
        simp [bm, b0, h, h']; grind
    · intro y hy; have : i ≠ y := fun e => hy e.symm
      simp [this]; grind
  rw [sum_congr inner, sum_mul, hv]; unfold even
  by_cases h : i = j <;> simp [h] <;> grind

/-- (iv): whatever is done on the far side of W severed pairs, X, our side is left in a combination of the same W states, one for each way
of the severed ends. -/
theorem no_more_directions (a b W : Nat) (ours : Fin a → Fin W → K) (theirs : Fin b → Fin W → K) (X : Fin b → Fin b → K) (y : Fin b) :
    ∃ c : Fin W → K, ∀ x, sum b (fun y' => X y y' * sum W fun t => ours x t * theirs y' t) = sum W fun t => c t * ours x t := by
  refine ⟨fun t => sum b fun y' => X y y' * theirs y' t, fun x => ?_⟩
  rw [sum_congr (g := fun y' => sum W fun t => X y y' * (ours x t * theirs y' t)) (fun y' => (sum_mul _ _ _).symm), sum_comm]
  refine sum_congr fun t => ?_
  rw [show sum b (fun y' => X y y' * theirs y' t) * ours x t = ours x t * sum b (fun y' => X y y' * theirs y' t) by grind, ← sum_mul]
  exact sum_congr fun y' => by grind
end

/-- (iii): a swap X on two ends of d = n + 2 levels each, which is the same under every change of basis of either end alone, is a number
times the identity, whatever weights its outcomes have. -/
theorem unrecorded_frames {K : Type} [CommRing K] (N : Numbers K) {n : Nat} (h2 : ∀ x : K, 2 * x = 0 → x = 0)
    (X : Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → K)
    (left : ∀ U, Frame N.bar U → ∀ i k j l, turned N.bar U (fun p q => X p k q l) i j = X i k j l)
    (right : ∀ U, Frame N.bar U → ∀ i k j l, turned N.bar U (fun p q => X i p j q) k l = X i k j l) :
    ∀ i k j l, X i k j l = if i = j ∧ k = l then X 0 0 0 0 else 0 := by
  -- an operator on one end that every change of basis leaves as it is
  have schur : ∀ Y : Fin (n + 2) → Fin (n + 2) → K, (∀ U, Frame N.bar U → ∀ i j, turned N.bar U Y i j = Y i j) →
      ∀ i j, Y i j = if i = j then Y 0 0 else 0 := fun Y h i j => by
    by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]
      have a := h _ (exch_frame N i 0) i i
      rw [turned_exch] at a
      rw [← a]; simp [tr2]
    · rw [ite_eq_right hij]
      have a := h _ (phase_frame N i) i j
      have hji : j ≠ i := fun e => hij e.symm
      simp only [turned_phase, ite_true, hji, ite_false, N.bar1] at a
      have hII := N.II
      exact h2 _ (by grind)
  intro i k j l
  have a := schur (fun p q => X p k q l) (fun U hU i j => left U hU i k j l) i j
  have b := schur (fun p q => X 0 p 0 q) (fun U hU k l => right U hU 0 k 0 l) k l
  rw [a, b]
  by_cases h1 : i = j <;> by_cases h2 : k = l <;> simp [h1, h2]

end Even
end ChainTheory
