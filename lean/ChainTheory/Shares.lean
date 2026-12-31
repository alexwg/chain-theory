import ChainTheory.Means

/- ChainTheory.Shares: Part S, chances as shares: one number for every network, what few records can give, what can still be undone.
   Checks Sec. S6 (Histories, Lemmas "One number" and "Shares"), Sec. S27 (Gravity, Lemma "One geometry while it can be undone"), and a step of Sec. S2. -/

set_option autoImplicit false

namespace ChainTheory
namespace Shares

open Lean.Grind
open Rules (sum sum_zero sum_mul sum_congr sum_const sum_comm num)

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-! ## The weight of a start (Lemma "One number") -/

section
variable (c : Nat → K) (times : ∀ r s, 0 < r → 0 < s → c (r * s) = c r * c s)
include times
omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem of_power (h1 : c 1 = 1) (r : Nat) (hr : 0 < r) : ∀ n : Nat, c (r ^ n) = c r ^ n
  | 0 => by rw [Nat.pow_zero, Semiring.pow_zero, h1]
  | n + 1 => by rw [Nat.pow_succ, times _ _ (Nat.pow_pos hr) hr, of_power h1 r hr n, Semiring.pow_succ]

/-- LEMMA "One number", the factor c(r) of a part with r ways, which multiplies: if c only falls and is zero anywhere, it is zero wherever
more than one way is open. -/
theorem no_zero_falling (pos : ∀ r, 0 < r → 0 ≤ c r) (falls : ∀ r s, 0 < r → r ≤ s → c s ≤ c r) (z : Nat) (hz : 0 < z) (cz : c z = 0) :
    ∀ r, 1 < r → c r = 0 := by
  have one : c 1 = c 1 * c 1 := by have := times 1 1 (by omega) (by omega); simpa using this
  have two : c 2 = 0 := by
    by_cases h1 : c 1 = 0
    · have := times 1 2 (by omega) (by omega)
      rw [h1] at this; simp only [Nat.one_mul] at this; grind
    · have h1' : c 1 = 1 := by grind
      have big : z ≤ 2 ^ z := Nat.le_of_lt Nat.lt_two_pow_self
      have a := falls z (2 ^ z) hz big
      have b := pos (2 ^ z) (Nat.pow_pos (by omega))
      have p := of_power c times h1' 2 (by omega) z
      exact Field.of_pow_eq_zero (c 2) z (by grind)
  intro r hr
  have a := falls 2 r (by omega) hr
  have b := pos r (by omega)
  grind
/-- If c only rises, a zero makes it zero at one way, and so everywhere. -/
theorem no_zero_rising (pos : ∀ r, 0 < r → 0 ≤ c r) (rises : ∀ r s, 0 < r → r ≤ s → c r ≤ c s) (z : Nat) (hz : 0 < z) (cz : c z = 0) :
    ∀ r, 0 < r → c r = 0 := by
  have a := rises 1 z (by omega) hz
  have b := pos 1 (by omega)
  intro r hr
  have := times 1 r (by omega) hr
  rw [Nat.one_mul, show c 1 = 0 by grind] at this
  rw [this]; grind
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- If c only falls, parts are ordered as their ways are: where n parts of r ways have no more ways than m parts of s ways, the weight of
the n is no less. So ln c / ln r is one number for all parts, and c(r) = r^(-beta). -/
theorem one_exponent (h1 : c 1 = 1) (falls : ∀ r s, 0 < r → r ≤ s → c s ≤ c r) (r s n m : Nat) (hr : 0 < r) (hs : 0 < s) (h : r ^ n ≤ s ^ m) :
    c s ^ m ≤ c r ^ n := by
  rw [← of_power c times h1 r hr, ← of_power c times h1 s hs]; exact falls _ _ (Nat.pow_pos hr) h
end

/-! ## What another theory writes in fewer bits (Lemma "Shares") -/

theorem sum_le : ∀ (n : Nat) (f g : Fin n → K), (∀ i, f i ≤ g i) → sum n f ≤ sum n g
  | 0, _, _, _ => by simp only [sum]; grind
  | n + 1, f, g, h => by
    have a := h 0; have b := sum_le n (fun i => f i.succ) (fun i => g i.succ) fun i => h i.succ
    simp only [sum]; grind
theorem one_of_sum : ∀ (n : Nat) (f : Fin n → K), (∀ i, 0 ≤ f i) → ∀ q, f q ≤ sum n f
  | 0, _, _ => fun q => q.elim0
  | n + 1, f, h => fun q => by
    have a := h 0; have b := Means.sum_nonneg n (fun i => f i.succ) fun i => h i.succ
    simp only [sum]
    induction q using Fin.cases with
    | zero => grind
    | succ q => have := one_of_sum n (fun i => f i.succ) (fun i => h i.succ) q; grind

/-- A step of Corollary "Distilling": the D orthogonal outcomes of a swap have weights that add up to D, and none is above one. So each is
one, and the outcomes are projections. -/
theorem each_weight_is_one : ∀ (D : Nat) (w : Fin D → K), sum D w = num D → (∀ i, w i ≤ 1) → ∀ i, w i = 1
  | 0, _, _, _ => fun i => i.elim0
  | D + 1, w, h, l => by
    have a := l 0
    have b := sum_le D (fun i => w i.succ) (fun _ => 1) fun i => l i.succ
    rw [sum_const] at b
    simp only [sum, num] at h
    have ih := each_weight_is_one D (fun i => w i.succ) (by grind) fun i => l i.succ
    intro i
    induction i using Fin.cases with
    | zero => grind
    | succ i => exact ih i
/-- LEMMA "Shares" (iii): the record u has the share s u, and each of k other theories, whose name has the weight w q, 2^(-l) for l bits,
gives it the share t q u. No name begins another, so the weights add up to one at most. Then the records that some theory writes with b
bits fewer, s u <= B w q t q u with B = 2^(-b), have the share B at most together. -/
theorem few_records (n k : Nat) (s : Fin n → K) (w : Fin k → K) (t : Fin k → Fin n → K) (B : K) (hB : 0 ≤ B) (hw : ∀ q, 0 ≤ w q)
    (names : sum k w ≤ 1) (ht : ∀ q u, 0 ≤ t q u) (whole : ∀ q, sum n (t q) ≤ 1) (short : Fin n → Bool)
    (fewer : ∀ u, short u = true → ∃ q, s u ≤ B * (w q * t q u)) :
    sum n (fun u => if short u then s u else 0) ≤ B := by
  have a : ∀ u, (if short u then s u else 0) ≤ B * sum k fun q => w q * t q u := fun u => by
    have p : ∀ q, 0 ≤ w q * t q u := fun q => OrderedRing.mul_nonneg (hw q) (ht q u)
    cases h : short u with
    | false => simp; exact OrderedRing.mul_nonneg hB (Means.sum_nonneg k _ p)
    | true =>
      simp
      obtain ⟨q, hq⟩ := fewer u h
      have r := OrderedRing.mul_nonneg hB (show 0 ≤ sum k (fun q => w q * t q u) - w q * t q u by have := one_of_sum k _ p q; grind)
      grind
  refine Std.le_trans (sum_le n _ _ a) ?_
  rw [sum_mul, sum_comm]
  have b : sum k (fun q => sum n fun u => w q * t q u) ≤ 1 := by
    refine Std.le_trans (sum_le k _ w fun q => ?_) names
    rw [sum_mul]
    have := OrderedRing.mul_nonneg (hw q) (show 0 ≤ 1 - sum n (t q) by have := whole q; grind)
    grind
  have := OrderedRing.mul_nonneg hB (show 0 ≤ 1 - sum k (fun q => sum n fun u => w q * t q u) by grind)
  grind

/-! ## What can still be undone (Lemma "One geometry while it can be undone") -/

/-- A history from point to point, each in the future of the last: q is the chance, given the records in the past of the point, that the
outcome will be undone. It ends, or it goes on in n ways of the chances p. -/
inductive History (K : Type) : Type
  | ends (q : K) : History K
  | goes (q : K) (n : Nat) (p : Fin n → K) (next : Fin n → History K) : History K
namespace History
def q : History K → K
  | ends q => q
  | goes q _ _ _ => q
/-- The chances are chances, and q is the mean of what it will be. -/
def Fair : History K → Prop
  | ends q => 0 ≤ q
  | goes q n p next => (∀ i, 0 ≤ p i) ∧ sum n p = 1 ∧ q = sum n (fun i => p i * (next i).q) ∧ ∀ i, (next i).Fair
/-- The chance that q ever comes to d along the history. -/
def comesTo [DecidableLE K] (d : K) : History K → K
  | ends q => if d ≤ q then 1 else 0
  | goes q n p next => if d ≤ q then 1 else sum n fun i => p i * (next i).comesTo d
theorem nonneg : ∀ h : History K, h.Fair → 0 ≤ h.q
  | ends _, h => h
  | goes _ n _ next, ⟨hp, _, hq, hn⟩ => by
    simp only [q]; rw [hq]; exact Means.sum_nonneg n _ fun i => OrderedRing.mul_nonneg (hp i) (nonneg (next i) (hn i))
/-- LEMMA "One geometry while it can be undone" (iii): the chance that q ever comes to d is q / d at most. So once q is e or less, the
chance that the outcome can ever again be undone with the chance d is e / d at most. -/
theorem seldom_undone [DecidableLE K] (d : K) (hd : 0 ≤ d) : ∀ h : History K, h.Fair → d * h.comesTo d ≤ h.q
  | ends q, h => by
    simp only [comesTo, History.q]; simp only [Fair] at h
    by_cases c : d ≤ q <;> simp [c] <;> grind
  | goes q n p next, ⟨hp, hs, hq, hn⟩ => by
    simp only [comesTo, History.q]
    by_cases c : d ≤ q
    · simp [c]; grind
    · simp only [c, ite_false]
      rw [← sum_mul, hq]
      refine sum_le n _ _ fun i => ?_
      have := OrderedRing.mul_nonneg (hp i) (show 0 ≤ (next i).q - d * (next i).comesTo d by have := seldom_undone d hd (next i) (hn i); grind)
      grind
end History
/-- For n such histories together, the chance is n e / d at most. -/
theorem many_histories [DecidableLE K] (n : Nat) (d e : K) (hd : 0 ≤ d) (h : Fin n → History K) (fair : ∀ i, (h i).Fair) (low : ∀ i, (h i).q ≤ e) :
    d * sum n (fun i => (h i).comesTo d) ≤ num n * e := by
  rw [← sum_mul, ← sum_const]
  exact sum_le n _ _ fun i => Std.le_trans (History.seldom_undone d hd (h i) (fair i)) (low i)
end

end Shares
end ChainTheory
