import ChainTheory.Swap
import ChainTheory.Rules

/- ChainTheory.Bounds: Part S, like and unlike ways, a bounded region, shared ends, and an odd number of insertions.
   Checks Sec. S30 (Horizons, Lemma "Like ways") and Sec. S41 (Inputs, Lemmas "Bounded, so finite" and "Shared ends"). -/

set_option autoImplicit false

namespace ChainTheory
namespace Bounds

open Lean.Grind
open Rules (sum sum_zero sum_mul sum_congr sum_const sum_one num)

/-! ## Like and unlike ways -/

section
variable {K : Type} [CommRing K]

/-- LEMMA "Like ways" (i): with the inside back in its one state between the two sides, the weight of a pair of ways is a product, and each
way goes on and off again at the worth one: all n^2 pairs count. -/
theorem all_pairs_count (n : Nat) (f g : Fin n → K) (hf : ∀ j, f j = 1) (hg : ∀ k, g k = 1) :
    sum n (fun j => sum n fun k => f j * g k) = num n * num n := by
  have : ∀ j, sum n (fun k => f j * g k) = num n := fun j => by
    rw [sum_congr (fun k => show f j * g k = 1 by rw [hf, hg]; grind), sum_const]; grind
  rw [sum_congr this, sum_const]
/-- (ii): with nothing between the two sides, a way at the one is the way at the other, and the n like pairs count alone. -/
theorem like_pairs_count (n : Nat) : sum n (fun j => sum n fun k => if k = j then (1 : K) else 0) = num n := by
  rw [sum_congr (fun j => (sum_one n j _ fun k h => ite_eq_right h).trans (ite_eq_left rfl)), sum_const]; grind
end

/-! ## A bounded region is finite -/

theorem split_count {α : Type} (p : α → Bool) : ∀ l : List α, l.length = l.countP p + (l.filter fun x => !p x).length
  | [] => rfl
  | x :: l => by
    have ih := split_count p l
    cases h : p x <;> simp [h] <;> omega

/-- LEMMA "Bounded, so finite" (i): let every row of a region cross one of L planes at least, and let no plane be crossed by more than B of
them. Then there are B L rows at most. -/
theorem chains_bounded {Chain : Type} (crosses : Nat → Chain → Bool) (B : Nat) : ∀ (L : Nat) (chains : List Chain),
    (∀ c ∈ chains, ∃ p, p < L ∧ crosses p c = true) → (∀ p, p < L → chains.countP (crosses p) ≤ B) → chains.length ≤ B * L
  | 0, chains, h, _ => by
    cases chains with
    | nil => simp
    | cons c l => obtain ⟨p, hp, _⟩ := h c (by simp); omega
  | L + 1, chains, h, b => by
    have s := split_count (crosses L) chains
    have fewer : ∀ p, (chains.filter fun c => !crosses L c).countP (crosses p) ≤ chains.countP (crosses p) := fun p => by
      rw [List.countP_filter]
      exact List.countP_mono_left fun x _ h => by simp only [Bool.and_eq_true] at h; exact h.1
    have r := chains_bounded crosses B L (chains.filter fun c => !crosses L c) (fun c hc => by
      rw [List.mem_filter] at hc
      obtain ⟨p, hp, hx⟩ := h c hc.1
      refine ⟨p, ?_, hx⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hp with q | q
      · exact q
      · subst q; rw [hx] at hc; exact absurd hc.2 (by simp))
      (fun p hp => Nat.le_trans (fewer p) (b p (by omega)))
    have t := b L (by omega)
    rw [Nat.mul_succ]; omega

/-! ## Shared ends -/

/-- LEMMA "Shared ends" (ii): where no qudit ends more than one pair, no swap makes a first one that does, because a swap keeps the
number of pairs at every qudit (Part C). -/
theorem no_first_shared_end (w : Swap.Network) (a b c d : Nat) (h : Swap.Admissible w a b c d) (alone : ∀ v, Swap.degree w v ≤ 1) :
    ∀ v, Swap.degree (Swap.swap w a b c d) v ≤ 1 := fun v => by rw [Swap.degree_swap w a b c d h v]; exact alone v

/-- (i): a swap takes two ends that share a third, the qudit n, with two different partners b and c. This n ends two pairs. -/
theorem swap_needs_shared_end (w : Swap.Network) (b c n : Nat) (hbc : b ≠ c) (hn : n ≠ b) (hb : Swap.has w b n = true)
    (hc : Swap.has w c n = true) : 2 ≤ Swap.degree w n := by
  induction w with
  | nil => simp [Swap.has] at hb
  | cons l w ih =>
    simp only [Swap.has, List.any_cons, Bool.or_eq_true] at hb hc ih
    simp only [Swap.degree, List.countP_cons] at ih ⊢
    have one : ∀ x, w.any (Swap.joins x n) = true → 1 ≤ w.countP (Swap.meets n) := fun x hx => by
      obtain ⟨m, hm, e⟩ := List.any_eq_true.mp hx
      refine List.countP_pos_iff.mpr ⟨m, hm, ?_⟩
      simp only [Swap.joins, Swap.meets, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e ⊢
      omega
    have meets : ∀ x, Swap.joins x n l = true → Swap.meets n l = true := fun x e => by
      simp only [Swap.joins, Swap.meets, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e ⊢
      omega
    rcases hb with hb | hb <;> rcases hc with hc | hc
    · simp only [Swap.joins, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb hc
      omega
    · have := one c hc; rw [ite_eq_left (meets b hb)]; omega
    · have := one b hb; rw [ite_eq_left (meets c hc)]; omega
    · have := ih hb hc; omega

/-! ## An odd number of insertions -/

/-- LEMMA "One insertion in a nucleon" (ii), the parity: an insertion takes the one handedness to the other, so an amplitude that joins the
two has an odd number of them. -/
theorem odd_insertions (n : Nat) : (Nat.repeat Bool.not n true = false) ↔ n % 2 = 1 := by
  have h : ∀ n, Nat.repeat Bool.not n true = decide (n % 2 = 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.repeat, ih]
      rcases Nat.mod_two_eq_zero_or_one n with e | e
      · have : (n + 1) % 2 = 1 := by omega
        simp [e, this]
      · have : (n + 1) % 2 = 0 := by omega
        simp [e, this]
  rw [h]; simp only [decide_eq_false_iff_not]; omega

end Bounds
end ChainTheory
