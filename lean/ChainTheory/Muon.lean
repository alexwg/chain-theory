import ChainTheory.Cosmology

/- ChainTheory.Muon: Part F, continued: the muon's mass in units of the electron's, in an interval.
   Checks Sec. S18 (Charged leptons): the paper's equation for m_mu/m_e, with the electron's polarization at one and two loops. -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part F, continued. The muon's mass -/

/-!
What this module checks: the number that solves the paper's equation for the muon,
  R = (963/67)^2 exp[(3/8) a/(pi (1 - D))],   D = (a/pi) [(2/3) ln R - 5/9] + (a/pi)^2 [(1/2) ln R + zeta(3) - 5/24],
with a = alpha(0), lies between 206.768 284 85 and 206.768 284 95, the paper's 206.768 2849. The right side goes up with R and
hardly moves, so it is enough that at the lower end it lies above R and at the upper end below: a solution lies between, and only
one. The strength of light that a photon of the muon's cloud meets is then a/(1 - D) = 1/136.0787.
The exponential, pi, and the logarithms, by e^l, are Part Q's series with their remainders; zeta(3) is the sum of 1/k^3 to 100 with
the rest between 1/(2 101^2) and 1/(2 100^2).
What rests on the paper: the equation itself (Lemmas "Which body ends a cloud" and "A cloud brings a factor"; Part R lists its
steps); the two coefficients of the electron's polarization, of which Part B checks the rational parts; and the terms of the
relative size (m_e/m_mu)^2 in the polarization, which are left out here and move the ratio by less than one part in 10^10. That a
rising function has a solution where it crosses the line, and that the series bound their functions, is ordinary analysis.
-/

namespace Muon

open Cosmology (unit grid expLo expHi piLo piHi)

/-! ## The numbers that enter -/

/-- alpha(0)/pi, below and above, over the grid: Part F's bracket of the readout over its dimension, and Part Q's of pi. -/
def lightLo : Nat := grid * (Values.bracket Values.numer).1.toNat * unit / (Values.dimR.toNat * Values.scale * piHi)
def lightHi : Nat := grid * (Values.bracket Values.numer).2.toNat * unit / (Values.dimR.toNat * Values.scale * piLo) + 1
/-- zeta(3), below and above, over the grid. -/
def zetaLo : Nat := (List.range 100).foldl (fun s k => s + grid / (k + 1) ^ 3) 0 + grid / (2 * 101 ^ 2)
def zetaHi : Nat := (List.range 100).foldl (fun s k => s + grid / (k + 1) ^ 3 + 1) 0 + grid / (2 * 100 ^ 2) + 1
/-- D at ln R = l, both over the grid, cut below and raised above. -/
def screenLo (x l z : Nat) : Nat := x * (6 * l - 5 * grid) / (9 * grid) + x * x * (12 * l + 24 * z - 5 * grid) / (24 * grid * grid)
def screenHi (x l z : Nat) : Nat :=
  x * (6 * l - 5 * grid) / (9 * grid) + 1 + (x * x * (12 * l + 24 * z - 5 * grid) / (24 * grid * grid) + 1)
/-- (3/8) x/(1 - D), over the grid. -/
def exponentLo (x d : Nat) : Nat := 3 * x * grid / (8 * (grid - d))
def exponentHi (x d : Nat) : Nat := 3 * x * grid / (8 * (grid - d)) + 1

theorem light_bracket : lightLo = 2322819463982327132330302606 ∧ lightHi = 2322819463982327132330302607 := by decide +kernel
theorem zeta_bracket : zetaLo = 1202056415462147956445743185611 ∧ zetaHi = 1202057400659677610401237745069 := by decide +kernel

/-! ## The two ends of the interval -/

/-- The ends, over 10^10, and their logarithms, below the one and above the other, over the grid. -/
def low : Nat := 2067682848500
def high : Nat := 2067682849500
def logLow : Nat := 533159876941285466442 * 10 ^ 10
def logHigh : Nat := 533159876989648782919 * 10 ^ 10
theorem logarithms : expHi logLow grid 80 * 10 ^ 10 < low * unit ∧ high * unit < expLo logHigh grid 80 * 10 ^ 10 := by decide +kernel

/-- What light screens there, and the exponents. -/
theorem screening :
    screenLo lightLo logLow zetaLo = 6985517257223955309979812176 ∧ screenHi lightHi logHigh zetaHi = 6985517263289812059011149384 := by
  rw [light_bracket.1, light_bracket.2, zeta_bracket.1, zeta_bracket.2]; decide +kernel
theorem exponents :
    exponentLo lightLo (screenLo lightLo logLow zetaLo) = 877184889174477066872214753 ∧
    exponentHi lightHi (screenHi lightHi logHigh zetaHi) = 877184889179835375308445382 := by
  rw [screening.1, screening.2, light_bracket.1, light_bracket.2]; decide +kernel

/-- S_1 of the muon and of the electron (Part B). -/
def muon : Nat := Leptons.networkM.firstPower 11
def electron : Nat := Leptons.networkE.firstPower 7
theorem first_powers : muon = 963 ∧ electron = 67 := by decide +kernel

/-- THE MUON'S MASS. At R = 206.768 284 85 the right side of the equation lies above R, and at 206.768 284 95 below. -/
theorem muon_mass :
    low * electron ^ 2 * unit < muon ^ 2 * expLo (exponentLo lightLo (screenLo lightLo logLow zetaLo)) grid 80 * 10 ^ 10 ∧
    muon ^ 2 * expHi (exponentHi lightHi (screenHi lightHi logHigh zetaHi)) grid 80 * 10 ^ 10 < high * electron ^ 2 * unit := by
  rw [exponents.1, exponents.2, first_powers.1, first_powers.2]; decide +kernel

/-- Against CODATA 2022's 206.768 2827(46): the interval lies 0.4 to 0.5 of its errors above it. -/
theorem muon_against_codata : 2067682827000 + 4 * 46000 / 10 ≤ low ∧ high ≤ 2067682827000 + 5 * 46000 / 10 := by decide

/-- The strength of light that the cloud meets: 1/136.0787, for (1 - D)/a = 31104 (1 - D)/(31104 a). -/
theorem effective_charge :
    1360787 * lightHi * piHi < 10000 * (grid - screenHi lightHi logHigh zetaHi) * unit ∧
    10000 * (grid - screenLo lightLo logLow zetaLo) * unit < 1360788 * lightLo * piLo := by
  rw [screening.1, screening.2, light_bracket.1, light_bracket.2]; decide +kernel

theorem main :
    (low * electron ^ 2 * unit < muon ^ 2 * expLo (exponentLo lightLo (screenLo lightLo logLow zetaLo)) grid 80 * 10 ^ 10 ∧
      muon ^ 2 * expHi (exponentHi lightHi (screenHi lightHi logHigh zetaHi)) grid 80 * 10 ^ 10 < high * electron ^ 2 * unit) ∧
    (2067682827000 + 4 * 46000 / 10 ≤ low ∧ high ≤ 2067682827000 + 5 * 46000 / 10) := ⟨muon_mass, muon_against_codata⟩

end Muon

end ChainTheory
