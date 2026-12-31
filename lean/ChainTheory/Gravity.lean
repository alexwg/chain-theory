import ChainTheory.Cosmology
import ChainTheory.Measurements

/- ChainTheory.Gravity: Part T, the size of G: a closed form in alpha(0), in an interval.
   Checks Sec. S27 (Gravity), Eqs. "G = a/4 ln 2" and alpha(0) [35 + 2 ln(M_a/m_e)] = [1 - alpha(0)^3]^2. -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part T. Gravity: the size of Newton's constant -/

/-!
What this part checks: with G M_a^2 = 1/(4 ln 2) and the light of an electron, alpha(0) [35 + 2 ln(M_a/m_e)] = f with
f = [1 - alpha(0)^3]^2, the closed form
  G m_e^2 = e^(35 - f/alpha(0))/(4 ln 2)
gives G = 6.674 339 * 10^-11 m^3 kg^-1 s^-2, between 6.674 338 and 6.674 340, at the electron's mass of CODATA 2022 and the
defined values of c and h. It lies 0.2 to 0.3 of the measurement's errors above CODATA 2022's 6.674 30(15). If light never shut
a measurement out (f = 1), it would be 6.673 628.
alpha(0) is Part A's readout, bracketed as in Part F; the 35 is the number of the other states of an electron's two dock links
(`Measurements.dock_states`); the exponential, ln 2, and pi are Part Q's series with their remainders.
What rests on the paper: the two equations, which Part R states with what each needs (`Inputs.Result.newton`,
`newton_by_light`). The electron's mass only turns the pure number G m_e^2 into metres, kilograms, and seconds.
-/

namespace Gravity

open Cosmology (unit grid terms expLo expHi lnTwoLo lnTwoHi piLo piHi)

/-! ## T1. The exponent -/

/-- alpha(0) = p/q, below and above. -/
def alphaDen : Nat := Values.dimR.toNat * Values.scale
def alphaLo : Nat := (Values.bracket Values.numer).1.toNat
def alphaHi : Nat := (Values.bracket Values.numer).2.toNat
/-- The three numbers, computed once: 31104 alpha(0) is 226.976 854 140 150 942..., cut off and raised at the thirtieth decimal. -/
theorem alpha_bracket : alphaLo = 226976854140150942965225657329357 ∧ alphaHi = 226976854140150942965225657329450 ∧
    alphaDen = 31104 * 10 ^ 30 := by decide +kernel
/-- (1 - (p/q)^3)^2/(p/q), over the grid, cut below: its value at p/q goes down as p goes up. -/
def freeOver (p q : Nat) : Nat := grid * (q ^ 3 - p ^ 3) ^ 2 / (q ^ 5 * p)
/-- The passages that no other state of the dock links needs, f/alpha(0) - 35 = 2 ln(M_a/m_e), below and above, over the grid. -/
def folds : Nat := Measurements.dockStates - 1
def exponentLo : Nat := freeOver alphaHi alphaDen - folds * grid
def exponentHi : Nat := freeOver alphaLo alphaDen + 1 - folds * grid

/-- Going down: of two fractions p/q with one denominator, the larger gives the smaller (1 - x^3)^2/x, so the bracket of alpha(0)
brackets the exponent. Here as a comparison of the crossed products. -/
theorem free_goes_down (p p' q : Nat) (h : p ≤ p') : (q ^ 3 - p' ^ 3) ^ 2 * p ≤ (q ^ 3 - p ^ 3) ^ 2 * p' :=
  Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le_sub_left (Nat.pow_le_pow_left h 3) _) 2) h

/-- The exponent's bracket, computed once. -/
theorem exponent_bracket : exponentLo = 102035892686877971404777959151873 ∧ exponentHi = 102035892686877971404777959151930 := by
  unfold exponentLo exponentHi
  rw [alpha_bracket.1, alpha_bracket.2.1, alpha_bracket.2.2]; decide +kernel
/-- The size of the electron against that of a bit: 2 ln(M_a/m_e) lies between 102.035 892 and 102.035 893, some 51 e-folds. -/
theorem exponent :
    102035892 * 10 ^ 24 < exponentLo ∧ exponentHi < 102035893 * 10 ^ 24 ∧ 2 * exponentHi ≤ grid * terms := by
  rw [exponent_bracket.1, exponent_bracket.2]; decide +kernel

/-! ## T2. The value -/

/-- (M_a/m_e)^2 = e^(f/alpha(0) - 35), below and above, times `unit`. -/
def ratioLo : Nat := expLo exponentLo grid terms
def ratioHi : Nat := expHi exponentHi grid terms
/-- h c in 10^-42 J m, by definition 6.626 070 15 * 10^-34 J s times 299 792 458 m/s; and CODATA 2022's m_e squared, in
10^-82 kg^2, with m_e = 9.109 383 7139 * 10^-31 kg. -/
def hc : Nat := 662607015 * 299792458
def mass2 : Nat := 91093837139 ^ 2

/-- G = h c/(8 pi ln 2 m_e^2 (M_a/m_e)^2) lies above X * 10^-17, and below. -/
abbrev Above (X : Nat) : Prop := X * (8 * piHi * lnTwoHi 150 * mass2 * ratioHi) < hc * unit ^ 3 * 10 ^ 57
abbrev Below (X : Nat) : Prop := hc * unit ^ 3 * 10 ^ 57 < X * (8 * piLo * lnTwoLo 150 * mass2 * ratioLo)

/-- NEWTON'S CONSTANT lies in (6.674 338, 6.674 340) * 10^-11 m^3 kg^-1 s^-2. -/
theorem newton : Above 6674338 ∧ Below 6674340 := by
  unfold Above Below ratioHi ratioLo; rw [exponent_bracket.1, exponent_bracket.2]; decide +kernel

/-- Against CODATA 2022's 6.674 30(15): between 0.2 and 0.3 of its errors above it. -/
theorem newton_against_codata : Above (6674300 + 30) ∧ Below (6674300 + 45) := by
  unfold Above Below ratioHi ratioLo; rw [exponent_bracket.1, exponent_bracket.2]; decide +kernel

/-- The rival in which light never shuts a measurement out, f = 1: 2 ln(M_a/m_e) is 1/alpha(0) - 35, and G is 6.673 628. -/
theorem newton_no_measurement_shut :
    let lo := expLo (grid * alphaDen / alphaHi - folds * grid) grid terms
    let hi := expHi (grid * alphaDen / alphaLo + 1 - folds * grid) grid terms
    6673628 * (8 * piHi * lnTwoHi 150 * mass2 * hi) < hc * unit ^ 3 * 10 ^ 57 ∧
    hc * unit ^ 3 * 10 ^ 57 < 6673629 * (8 * piLo * lnTwoLo 150 * mass2 * lo) := by
  rw [alpha_bracket.1, alpha_bracket.2.1, alpha_bracket.2.2]; decide +kernel

/-- The pure number G m_e^2 = e^(35 - f/alpha(0))/(4 ln 2) lies between 1.75175 and 1.75185 times 10^-45: the paper's 1.7518. -/
theorem pure_number :
    175175 * (4 * lnTwoHi 150 * ratioHi) < unit ^ 2 * 10 ^ 50 ∧
    unit ^ 2 * 10 ^ 50 < 175185 * (4 * lnTwoLo 150 * ratioLo) := by
  unfold ratioHi ratioLo; rw [exponent_bracket.1, exponent_bracket.2]; decide +kernel

/-! ## T3. One path, two lengths -/

section
open Lean.Grind
variable {K : Type} [Field K]

/-- LEMMA "One path, two lengths" (i), over any field: the passages of the last photon, 1/a, less those of the light that an electron keeps,
(1 - a^3)^2/a, are 2 a^2 - a^5. -/
theorem two_lengths (a : K) (h : a ≠ 0) :
    1 / a - (1 - a * a * a) * (1 - a * a * a) / a = 2 * (a * a) - a * a * a * a * a := by grind

/-- (ii), the exponents: with L = ln(M_a/m_e) and a (35 + 2 L) = (1 - a^3)^2, the exponent 2/a of the last horizon's count is
70 + epsilon + 4 L with epsilon = 4 a^2 - 2 a^5, so this count is 67^2 e^(70 + epsilon) (M_a/m_e)^4. -/
theorem horizon_by_the_electron (a L : K) (h : a ≠ 0)
    (light : a * (35 + 2 * L) = (1 - a * a * a) * (1 - a * a * a)) :
    2 / a = 70 + (4 * (a * a) - 2 * (a * a * a * a * a)) + 4 * L := by
  have e := two_lengths a h
  have f : 35 + 2 * L = (1 - a * a * a) * (1 - a * a * a) / a := by rw [← light]; grind
  grind
end

theorem main : (Measurements.dockStates - 1 = 35 ∧ 102035892 * 10 ^ 24 < exponentLo ∧ exponentHi < 102035893 * 10 ^ 24) ∧
    (Above 6674338 ∧ Below 6674340) ∧ (Above (6674300 + 30) ∧ Below (6674300 + 45)) :=
  ⟨⟨by decide, exponent.1, exponent.2.1⟩, newton, newton_against_codata⟩

end Gravity

end ChainTheory
