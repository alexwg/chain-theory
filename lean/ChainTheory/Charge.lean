import ChainTheory.Algebra

/- ChainTheory.Charge: Part E, the charges of a generation and the anomaly sums.
   Checks Sec. S10 (Symmetries) and Sec. S13 (Generations, Proposition "Charges from anomaly freedom"). -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part E. The charge content's arithmetic -/

/-!
The arithmetic of the charge-content lemma, scaled by 6 to stay in the integers.
  (a) The traceless per-dimension weights at (2,3): every integer solution of 2x + 3y = 0 is (3t, −2t); no
      ququart weight is traceless at both (2,4) and (3,4).
  (b) On the pair ket, x + y = 1 at (3, −2): Y = 1/6.
  (c) Quantization: 6Q = 6T₃ + 3n₂ − 2n₃ with 6T₃ = ±3 meets Q ≡ −t/3 (mod 1), t = n₃, iff n₂ is odd.
  (d) Leptons (n₂ = −1, n₃ = 0): Q = −1, 0. Quarks (n₂ = 1, n₃ = 1): Q = −1/3, 2/3.
  (e) Check AN's anomaly sums vanish on the resulting content.
  (f) The converse: which hypercharges cancel them, and why a body has one dark doublet.
-/

namespace Charge

/-! (a) -/
theorem weights_line (x y : Int) (h : 2 * x + 3 * y = 0) : ∃ t : Int, x = 3 * t ∧ y = -2 * t :=
  ⟨x / 3, by omega, by omega⟩

theorem no_ququart_weight (z : Int) : ¬ (2 * 3 + 4 * z = 0 ∧ 3 * (-2) + 4 * z = 0) := by omega

/-! (b) -/
theorem pair_ket : (3 : Int) + (-2) = 1 := by decide

/-! (c) -/
theorem quantization (s n₂ n₃ : Int) (hs : s = 3 ∨ s = -3) :
    (s + 3 * n₂ - 2 * n₃ + 2 * n₃) % 6 = 0 ↔ n₂ % 2 = 1 := by omega

/-! (d) -/
def sixQ (s n₂ n₃ : Int) : Int := s + 3 * n₂ - 2 * n₃

theorem bodies :
    sixQ (-3) (-1) 0 = -6 ∧ sixQ 3 (-1) 0 = 0 ∧ sixQ (-3) 1 1 = -2 ∧ sixQ 3 1 1 = 4 := by decide

/-! (e) 6Y per Weyl field, with multiplicity: Q_L 1 (×6), L −3 (×2), u^c −4 (×3), d^c 2 (×3), e^c 6 (×1). -/
theorem anomalies :
    (2 * 1 + (-4) + 2 = 0) ∧                                                -- SU(3)²U(1): Q_L (2 per colour), u^c, d^c
    (3 * 1 + (-3) = 0) ∧                                                    -- SU(2)²U(1): Q_L (3 colours), L
    (6 * 1 ^ 3 + 3 * (-4) ^ 3 + 3 * 2 ^ 3 + 2 * (-3) ^ 3 + 6 ^ 3 = (0 : Int)) ∧   -- U(1)³
    (6 * 1 + 3 * (-4) + 3 * 2 + 2 * (-3) + 6 = (0 : Int)) := by decide       -- gravitational

/-- CHARGES FROM ANOMALY FREEDOM (Proposition "Charges from anomaly freedom"). Hypercharges q, u, d, l, e of a quark doublet of color
triplets, its two singlets, a lepton doublet, and one charged singlet, in a common unit and as left-handed fields: the anomalies of SU(3)^2
U(1), SU(2)^2 U(1), gravity, and U(1)^3 cancel exactly when they are the Standard Model's up to scale, the two quark singlets in either
order, or the vector-like solution q = 0. -/
theorem anomaly_free (q u d l e : Int) (h3 : 2 * q + u + d = 0) (h2 : 3 * q + l = 0)
    (hg : 6 * q + 3 * u + 3 * d + 2 * l + e = 0)
    (hc : 6 * q ^ 3 + 3 * u ^ 3 + 3 * d ^ 3 + 2 * l ^ 3 + e ^ 3 = 0) :
    (q = 0 ∧ l = 0 ∧ e = 0 ∧ d = -u) ∨
    (l = -3 * q ∧ e = 6 * q ∧ ((u = -4 * q ∧ d = 2 * q) ∨ (u = 2 * q ∧ d = -4 * q))) := by
  have hl : l = -3 * q := by omega
  have he : e = 6 * q := by omega
  have hd : d = -2 * q - u := by omega
  subst hl he hd
  have key : q * ((u + 4 * q) * (u - 2 * q)) = 0 := by grind
  rcases Int.mul_eq_zero.mp key with h | h
  · left; subst h; omega
  · right; refine ⟨rfl, rfl, ?_⟩
    rcases Int.mul_eq_zero.mp h with h | h
    · left; omega
    · right; omega
/-- One dark doublet: with n of them the quark bodies of a generation give SU(3)^3 = 2^n - 2, which cancels at n = 1 alone. -/
theorem one_doublet (n : Nat) : ((2 : Int) ^ n - 2 = 0 ↔ n = 1) := by
  constructor
  · intro h
    match n with
    | 0 => simp at h
    | 1 => rfl
    | m + 2 =>
      have : (2 : Int) ^ (m + 2) = 4 * 2 ^ m := by rw [Int.pow_succ, Int.pow_succ]; omega
      have p : (0 : Int) < 2 ^ m := Int.pow_pos (by decide)
      omega
  · rintro rfl; rfl

theorem main :
    (∀ x y : Int, 2 * x + 3 * y = 0 → ∃ t : Int, x = 3 * t ∧ y = -2 * t) ∧
    (∀ z : Int, ¬ (2 * 3 + 4 * z = 0 ∧ 3 * (-2) + 4 * z = 0)) ∧
    ((3 : Int) + (-2) = 1) ∧
    (∀ s n₂ n₃ : Int, (s = 3 ∨ s = -3) → ((s + 3 * n₂ - 2 * n₃ + 2 * n₃) % 6 = 0 ↔ n₂ % 2 = 1)) ∧
    (sixQ (-3) (-1) 0 = -6 ∧ sixQ 3 (-1) 0 = 0 ∧ sixQ (-3) 1 1 = -2 ∧ sixQ 3 1 1 = 4) ∧
    type_of% anomalies ∧ type_of% anomaly_free ∧ type_of% one_doublet :=
  ⟨weights_line, no_ququart_weight, pair_ket, quantization, bodies, anomalies, anomaly_free, one_doublet⟩

end Charge

end ChainTheory
