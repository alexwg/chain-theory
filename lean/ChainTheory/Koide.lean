import ChainTheory.Means
import ChainTheory.Leptons

/- ChainTheory.Koide: Part S, Koide's ratio from the counts of the leptons.
   Checks Sec. S18 (Charged leptons, Lemma "Koide's ratio from counts"). -/

set_option autoImplicit false

namespace ChainTheory
namespace Koide

open Lean.Grind

/-! ## No three whole numbers -/

theorem square_mod_three (x : Int) : x * x % 3 = 0 ∧ x % 3 = 0 ∨ x * x % 3 = 1 := by
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h with h | h | h <;> rw [Int.mul_emod, h] <;> simp
/-- 2 t^2 = q^2 + 3 p^2 has no whole solution but zero: 2 is no square modulo 3, so one could divide by three without end. -/
theorem descent : ∀ (n : Nat) (t q p : Int), t.natAbs ≤ n → 2 * (t * t) = q * q + 3 * (p * p) → t = 0
  | 0, t, _, _, h, _ => by omega
  | n + 1, t, q, p, h, e => by
    have ht := square_mod_three t
    have hq := square_mod_three q
    have t3 : t % 3 = 0 ∧ q % 3 = 0 := by omega
    obtain ⟨a, rfl⟩ := Int.dvd_of_emod_eq_zero t3.1
    obtain ⟨b, rfl⟩ := Int.dvd_of_emod_eq_zero t3.2
    have e1 : 3 * (2 * (a * a)) = 3 * (b * b) + p * p := by grind
    have hp := square_mod_three p
    have p3 : p % 3 = 0 := by omega
    obtain ⟨d, rfl⟩ := Int.dvd_of_emod_eq_zero p3
    have e2 : 2 * (a * a) = b * b + 3 * (d * d) := by grind
    by_cases z : a = 0
    · rw [z]; rfl
    · rw [descent n a b d (by omega) e2]; rfl

/-- LEMMA "Koide's ratio from counts" (ii): no three positive whole numbers give the ratio 2/3 exactly. -/
theorem no_whole_numbers (n1 n2 n3 : Nat) (h : 0 < n1 + n2 + n3) :
    3 * (n1 * n1 + n2 * n2 + n3 * n3) ≠ 2 * ((n1 + n2 + n3) * (n1 + n2 + n3)) := by
  intro e
  have e' : (3 : Int) * (n1 * n1 + n2 * n2 + n3 * n3) = 2 * ((n1 + n2 + n3) * (n1 + n2 + n3)) := by exact_mod_cast e
  have := descent _ (n1 + n2 + n3) (n1 + n2 - 2 * n3) (n1 - n2) (Nat.le_refl _) (by grind)
  omega

/-! ## Why it is near two thirds -/

section
variable {K : Type} [Field K]

/-- Koide's ratio of three masses whose square roots are x, y, and z: the sum of the masses over the square of the sum of the roots. -/
def ratio (x y z : K) : K := (x * x + y * y + z * z) / ((x + y + z) * (x + y + z))

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- To divide by a number from one on makes nothing larger. -/
theorem small (N D c : K) (hD : 1 ≤ D) (hc : 0 ≤ c) (hN : N ≤ c) : N * D⁻¹ ≤ c := by
  have pos : 0 < D := by have : (0 : K) < 1 := OrderedRing.zero_lt_one; grind
  have i0 := (Field.IsOrdered.inv_pos_iff (a := D)).mpr pos
  have i : D * D⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have p := OrderedRing.mul_nonneg (show 0 ≤ c - N by grind) (show 0 ≤ D⁻¹ by grind)
  have q := OrderedRing.mul_nonneg hc (OrderedRing.mul_nonneg (show 0 ≤ D - 1 by grind) (show 0 ≤ D⁻¹ by grind))
  rw [show c * ((D - 1) * D⁻¹) = c - c * D⁻¹ by grind] at q
  rw [show (c - N) * D⁻¹ = c * D⁻¹ - N * D⁻¹ by grind] at p
  generalize N * D⁻¹ = x at *; generalize c * D⁻¹ = y at *
  clear i; grind
theorem over (t x y : K) (t0 : 0 < t) (d : x ≤ t * y) : x * t⁻¹ ≤ y := by
  have it := (Field.IsOrdered.inv_pos_iff (a := t)).mpr t0
  have tt : t * t⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have p := OrderedRing.mul_nonneg (show 0 ≤ t * y - x by grind) (show 0 ≤ t⁻¹ by grind)
  rw [show (t * y - x) * t⁻¹ = y - x * t⁻¹ by grind] at p
  clear tt; grind
/-- Of three parts 1, r, and s with r at most u and s at most u^3, for u at most one, the ratio is 1 / (1 + 2 r) up to 4 u^3. -/
theorem leading (u r s : K) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hr : 0 ≤ r) (hru : r ≤ u) (hs : 0 ≤ s) (hsu : s ≤ u * u * u) :
    ratio s r 1 - 1 / (1 + 2 * r) ≤ 4 * (u * u * u) ∧ 1 / (1 + 2 * r) - ratio s r 1 ≤ 4 * (u * u * u) := by
  have grow : ∀ {a b x y : K}, 0 ≤ a → a ≤ b → 0 ≤ x → x ≤ y → a * x ≤ b * y := fun {a b x y} ha hab hx hxy => by
    have p := OrderedRing.mul_nonneg ha (show 0 ≤ y - x by grind)
    have q := OrderedRing.mul_nonneg (show 0 ≤ b - a by grind) (show 0 ≤ y by grind)
    grind
  have r1 : r ≤ 1 := by grind
  have rr := grow hr hru hr hru
  have rr0 := OrderedRing.mul_nonneg hr hr
  have rrr := grow rr0 rr hr hru
  have rrr0 := OrderedRing.mul_nonneg rr0 hr
  have uu := grow hu hu1 hu hu1
  have uuu := grow (OrderedRing.mul_nonneg hu hu) uu hu hu1
  have s1 : s ≤ 1 := by grind
  have rs := grow hr r1 hs hsu
  have rs0 := OrderedRing.mul_nonneg hr hs
  have rss := grow rs0 rs hs s1
  have rss0 := OrderedRing.mul_nonneg rs0 hs
  -- the difference is N over D, with D no less than one
  have big : ∀ {a b : K}, 1 ≤ a → 1 ≤ b → 1 ≤ a * b := fun {a b} ha hb => by
    have := OrderedRing.mul_nonneg (show 0 ≤ a - 1 by grind) (show 0 ≤ b - 1 by grind); grind
  have dX := big (show 1 ≤ s + r + 1 by grind) (show 1 ≤ s + r + 1 by grind)
  have dD := big dX (show 1 ≤ 1 + 2 * r by grind)
  have e : ratio s r 1 - 1 / (1 + 2 * r)
      = (2 * (r * r * r + r * s * s - s - r * s)) * ((s + r + 1) * (s + r + 1) * (1 + 2 * r))⁻¹ := by
    unfold ratio
    have a0 : (s + r + 1) * (s + r + 1) ≠ 0 := by grind
    have b0 : 1 + 2 * r ≠ 0 := by grind
    have c0 : (s + r + 1) * (s + r + 1) * (1 + 2 * r) ≠ 0 := by grind
    grind
  have u3 : 0 ≤ u * u * u := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hu hu) hu
  constructor
  · rw [e]; exact small _ _ _ dD (by grind) (by grind)
  · have := small (-(2 * (r * r * r + r * s * s - s - r * s))) _ (4 * (u * u * u)) dD (by grind) (by grind)
    grind

theorem cancel (x y z : K) (hy : y ≠ 0) (hz : z ≠ 0) : x * z / (y * z) = x / y := by
  have : y * z ≠ 0 := by grind
  grind
/-- LEMMA "Koide's ratio from counts" (i): let the counts be S_e = c + h, S_mu = b^2 (c + 2 h), and S_tau = b^3 (c + 3 h), for any core c
and any hub h from zero on, not both zero, and any number b of values from one on. Then S_tau / S_mu = b (c + 3 h) / (c + 2 h), and
Koide's ratio is 1 / (1 + 2 S_mu / S_tau) up to 4 / b^3. -/
theorem from_counts (b c h : K) (hb : 1 ≤ b) (hc : 0 ≤ c) (hh : 0 ≤ h) (some : 0 < c + h) :
    let e := c + h; let m := b * b * (c + 2 * h); let t := b * b * b * (c + 3 * h)
    t / m = b * ((c + 3 * h) / (c + 2 * h)) ∧
      ratio e m t - 1 / (1 + 2 * (m / t)) ≤ 4 / (b * b * b) ∧ 1 / (1 + 2 * (m / t)) - ratio e m t ≤ 4 / (b * b * b) := by
  intro e m t
  have b0 : 0 < b := by have : (0 : K) < 1 := OrderedRing.zero_lt_one; grind
  have c2 : 0 < c + 2 * h := by grind
  have c3 : 0 < c + 3 * h := by grind
  have bb := OrderedRing.mul_pos b0 b0
  have bbb := OrderedRing.mul_pos bb b0
  have m0 : 0 < m := OrderedRing.mul_pos bb c2
  have t0 : 0 < t := OrderedRing.mul_pos bbb c3
  have i0 := (Field.IsOrdered.inv_pos_iff (a := b)).mpr b0
  have it := (Field.IsOrdered.inv_pos_iff (a := t)).mpr t0
  have ib : b * b⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have tt : t * t⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have i1 : b⁻¹ ≤ 1 := by
    have := OrderedRing.mul_nonneg (show 0 ≤ b - 1 by grind) (show 0 ≤ b⁻¹ by grind); grind
  -- m / t is at most 1 / b, and e / t at most 1 / b^3
  have hm : m * t⁻¹ ≤ b⁻¹ := over t m b⁻¹ t0 (by
    have : t * b⁻¹ = m + b * b * h := by simp only [t, m]; grind
    have := OrderedRing.mul_nonneg (show 0 ≤ b * b by grind) hh
    grind)
  have he : e * t⁻¹ ≤ b⁻¹ * b⁻¹ * b⁻¹ := over t e _ t0 (by
    have : t * (b⁻¹ * b⁻¹ * b⁻¹) = e + 2 * h := by simp only [t, e]; grind
    grind)
  have l := leading b⁻¹ (m * t⁻¹) (e * t⁻¹) (by grind) i1 (OrderedRing.mul_nonneg (by grind) (by grind)) hm
    (OrderedRing.mul_nonneg (by grind) (by grind)) he
  have q : ratio (e * t⁻¹) (m * t⁻¹) 1 = ratio e m t := by
    unfold ratio
    have a0 : 0 < (e + m + t) * (e + m + t) := OrderedRing.mul_pos (by grind) (by grind)
    have a1 : (e * t⁻¹ + m * t⁻¹ + 1) * (e * t⁻¹ + m * t⁻¹ + 1) = (e + m + t) * (e + m + t) * (t⁻¹ * t⁻¹) := by grind
    have a2 : (e * t⁻¹) * (e * t⁻¹) + (m * t⁻¹) * (m * t⁻¹) + 1 * 1 = (e * e + m * m + t * t) * (t⁻¹ * t⁻¹) := by grind
    have a3 : 0 < t⁻¹ * t⁻¹ := OrderedRing.mul_pos it it
    rw [a1, a2]
    exact cancel _ _ _ (fun h => by rw [h] at a0; grind) (fun h => by rw [h] at a3; grind)
  rw [q] at l
  have p : 4 * (b⁻¹ * b⁻¹ * b⁻¹) = 4 / (b * b * b) := by grind
  rw [p] at l
  have w : m / t = m * t⁻¹ := Field.div_eq_mul_inv m t
  rw [w]
  refine ⟨?_, l.1, l.2⟩
  have : c + 2 * h ≠ 0 := by grind
  have : m ≠ 0 := by grind
  simp only [t, m] at *
  grind

/-- With a core as heavy as a hub, going from the muon to the tau brings 4 b / 3, and the leading form is 2 b / (2 b + 3): 2/3 at three
values. -/
theorem even_core (b c : K) (hb : 0 < b) (hc : 0 < c) :
    1 / (1 + 2 * ((b * b * (c + 2 * c)) / (b * b * b * (c + 3 * c)))) = 2 * b / (2 * b + 3) := by
  have z := OrderedRing.mul_pos (OrderedRing.mul_pos hb hb) hc
  rw [show b * b * (c + 2 * c) = 3 * (b * b * c) by grind, show b * b * b * (c + 3 * c) = (4 * b) * (b * b * c) by grind,
    cancel 3 (4 * b) (b * b * c) (by grind) (by grind)]
  have e : 1 + 2 * (3 / (4 * b)) = (2 * b + 3) / (2 * b) := by
    have : 4 * b ≠ 0 := by grind
    have : 2 * b ≠ 0 := by grind
    grind
  have p : 0 < 2 * b + 3 := by grind
  rw [e]; grind
end

/-- At the counts of the three networks, the ratio lies 993.0 to 993.2 parts in a million above 2/3. -/
theorem at_the_counts :
    let e := Leptons.networkE.firstPower 7; let m := Leptons.networkM.firstPower 11; let t := Leptons.networkT.firstPower 15
    let above := 3 * (e * e + m * m + t * t) - 2 * ((e + m + t) * (e + m + t)); let unit := 3 * ((e + m + t) * (e + m + t))
    9930 * unit ≤ 10000000 * above ∧ 10000000 * above ≤ 9932 * unit := by decide +kernel

end Koide
end ChainTheory
