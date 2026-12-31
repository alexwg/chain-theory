import ChainTheory.Coupling
import ChainTheory.Leptons

/- ChainTheory.Values: Part F, certified values: intervals for 1/alpha(0) and m_p/m_e.
   Checks Sec. S15 (Couplings), Sec. S17 (Mass), and Sec. S22 (Hadrons). -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part F. Certified values -/

/-!
What this part checks, on the counts that Parts A, A8, and B compute, which it evaluates and does not restate:
intervals for the inverse coupling and for the proton-to-electron mass ratio, each narrower than its CODATA 2022
uncertainty and placed against it; the bare counts' agreement, the nucleon's and the muon's; and the counts' relation
that checks v, with the charged unit (A9) and with its rival interpretations, the site rule's unit and the per-copy one (A8).
The algebraic numbers are computed exactly in Z[sqrt 2, sqrt 3], a value a + b sqrt 2 + c sqrt 3 + d sqrt 6 kept as its
four integers. A value is bracketed by replacing each root sqrt k by the integers floor(sqrt k * D) and that plus one,
over D = 10^30, the lower or the upper by the sign of its coefficient; Lean checks the brackets (`root_brackets`)
and all the arithmetic. That a linear form whose variables lie in brackets lies between its bracketed values is
ordinary arithmetic and is not formalized here.
What rests on the paper: the readout's identification with alpha(0), and the counts' with the masses; m_p/m_e = (S_N/S_E)^2 (1 - alpha^3) [1
- alpha^3 - alpha^2 (1 - alpha)/3], the paper's equation for m_p/m_e, S_N the nucleon's S_1 (A8) and S_E the electron's (Part B) (Sec. S17,
Mass); and the counts' relation v = (S/S_E)^2 m_e, S the charged unit (A9), which checks v: v is a datum, taken from G_F, and is not derived
here. The measured values in the statements are CODATA 2022's and, for v, G_F's.
This part's main theorem depends on Part 0 and on the definitions of Parts A and B, whose counts it evaluates.
-/

namespace Values


/-- A readout's terms (radicand, coefficient) as a number of Z[sqrt 2, sqrt 3]. -/
def ofTerms (ts : List (Nat × Int)) : R4 :=
  ts.foldl (fun x t =>
    R4.add x (if t.1 = 1 then ⟨t.2, 0, 0, 0⟩ else if t.1 = 2 then ⟨0, t.2, 0, 0⟩
      else if t.1 = 3 then ⟨0, 0, t.2, 0⟩ else ⟨0, 0, 0, t.2⟩)) (R4.ofInt 0)

/-- The integer square root, by bisection: the largest m with m * m ≤ n, for n < 2^256. -/
def isqrtGo (n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let m := (lo + hi) / 2
      if m * m ≤ n then isqrtGo n fuel m hi else isqrtGo n fuel lo m
def isqrt (n : Nat) : Nat := isqrtGo n 256 0 (n + 1)

/-- The scale of the brackets. -/
def scale : Nat := 10 ^ 30
/-- floor(sqrt k * D). -/
def root (k : Nat) : Nat := isqrt (k * scale * scale)

/-- A coefficient times a bracketed root: the lower and the upper value, by the coefficient's sign. -/
def term (coef : Int) (r : Nat) : Int × Int :=
  if coef ≥ 0 then (coef * (r : Int), coef * ((r : Int) + 1)) else (coef * ((r : Int) + 1), coef * (r : Int))
/-- A number of Z[sqrt 2, sqrt 3] bracketed, times D. -/
def bracket (x : R4) : Int × Int :=
  let t2 := term x.b (root 2)
  let t3 := term x.c (root 3)
  let t6 := term x.d (root 6)
  (x.a * (scale : Int) + t2.1 + t3.1 + t6.1, x.a * (scale : Int) + t2.2 + t3.2 + t6.2)

/-! ## F1. The counts it evaluates -/

/-- The coupling's readout: its numerator and its dimension (Part A). -/
def numer : R4 := ofTerms (Coupling.readout Coupling.objectWorld Coupling.objectTwoPoint).1
def dimR : Int := (Coupling.readout Coupling.objectWorld Coupling.objectTwoPoint).2
/-- S_1 of the nucleon (A8), of the electron, and of the muon (Part B), and the gauge interpretation's units with the state held, the
charged unit's rival interpretations, 36^3 - 3 under the site rule and 36^3 - 11 per copy (A8). -/
def nucleon : Int := Coupling.stringOutcomes 3 * Coupling.recordWays Coupling.objectWorld Coupling.objectTwoPoint
def electron : Int := Leptons.networkE.firstPower 7
def muon : Int := Leptons.networkM.firstPower 11
def held : Int := Coupling.heldUnit Coupling.objectWorld Coupling.objectTwoPoint
def heldPerCopy : Int := Coupling.heldUnitPerCopy Coupling.objectWorld Coupling.objectTwoPoint
/-- The charged unit, 36^3 - 4^2, the space of the measured ends with the state held less the whole algebra of the two qubits (A9). -/
def charged : Int := Coupling.chargedUnit Coupling.objectWorld Coupling.objectTwoPoint

/-! ## F2. The inverse coupling -/

/-- With alpha = numer/dimR, the inverse coupling is dimR/numer; bracketing numer gives the interval
[dimR D / hi, dimR D / lo]. -/
def alphaInvNum : Int := dimR * (scale : Int)

/-! ## F3. The proton-to-electron mass ratio

m_p/m_e = (S_N/S_E)^2 (1 - a^3) [1 - a^3 - a^2 (1 - a)/3] with a = N/q, the paper's equation for m_p/m_e: over the common
denominator
3 S_E^2 q^6 it is S_N^2 (q^3 - N^3)(3 q^3 - q N^2 - 2 N^3), an element of Z[sqrt 2, sqrt 3]. -/
def protonNum : R4 :=
  let q := dimR
  let qc := R4.ofInt (q * q * q)
  let A := R4.add qc (R4.smul (-1) (R4.cube numer))
  let B := R4.add (R4.add (R4.ofInt (3 * q * q * q)) (R4.smul (-q) (R4.mul numer numer))) (R4.smul (-2) (R4.cube numer))
  R4.smul (nucleon * nucleon) (R4.mul A B)
def protonDen : Int := 3 * electron * electron * dimR ^ 6 * (scale : Int)

/-- X / 10^k < n / d, for d > 0. -/
def decLt (X : Int) (k : Nat) (n d : Int) : Bool := decide (d > 0) && decide (X * d < n * 10 ^ k)
/-- n / d < X / 10^k, for d > 0. -/
def ltDec (n d : Int) (X : Int) (k : Nat) : Bool := decide (d > 0) && decide (n * 10 ^ k < X * d)

theorem root_brackets :
    [2, 3, 6].all (fun k => decide (root k * root k ≤ k * scale * scale) &&
      decide (k * scale * scale < (root k + 1) * (root k + 1))) = true := by decide +kernel

theorem radicands : (Coupling.readout Coupling.objectWorld Coupling.objectTwoPoint).1.all
    (fun t => decide (t.1 = 1 ∨ t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 6) && decide (t.2 > 0)) = true := by decide +kernel

/-- The inverse coupling lies in (137.035 999 189 565, 137.035 999 189 575): 137.035 999 189 57 to the paper's digits. -/
theorem alpha_inverse :
    decLt 137035999189565 12 alphaInvNum (bracket numer).2 = true ∧
    ltDec alphaInvNum (bracket numer).1 137035999189575 12 = true := by decide +kernel

/-- Against CODATA 2022's 137.035 999 177(21): between 0.5 sigma and 0.7 sigma above it. -/
theorem alpha_inverse_against_codata :
    decLt (1370359991770 + 105) 10 alphaInvNum (bracket numer).2 = true ∧
    ltDec alphaInvNum (bracket numer).1 (1370359991770 + 147) 10 = true := by decide +kernel

/-- m_p/m_e lies in (1836.152 673 4365, 1836.152 673 4375). -/
theorem proton_electron :
    decLt 18361526734365 10 (bracket protonNum).1 protonDen = true ∧
    ltDec (bracket protonNum).2 protonDen 18361526734375 10 = true := by decide +kernel

/-- Against CODATA 2022's 1836.152 673 426(32): between 0.3 sigma and 0.4 sigma above it. -/
theorem proton_electron_against_codata :
    decLt (18361526734260 + 96) 10 (bracket protonNum).1 protonDen = true ∧
    ltDec (bracket protonNum).2 protonDen (18361526734260 + 128) 10 = true := by decide +kernel

/-! ## F4. The bare counts -/

/-- (S_N/S_E)^2, the nucleon's count alone, lies 18.3 to 18.5 parts per million above CODATA 2022's m_p/m_e,
1836.152 673 426. -/
theorem nucleon_bare :
    1836152673426 * 10000183 * (electron * electron) < nucleon * nucleon * 10 ^ 16 ∧
    nucleon * nucleon * 10 ^ 16 < 1836152673426 * 10000185 * (electron * electron) := by decide +kernel

/-- (S_M/S_E)^2, the muon's leading order, lies 0.087% to 0.088% below CODATA 2022's m_mu/m_e, 206.768 2827. -/
theorem muon_bare :
    2067682827 * 99912 * (electron * electron) < muon * muon * 10 ^ 12 ∧
    muon * muon * 10 ^ 12 < 2067682827 * 99913 * (electron * electron) := by decide +kernel

/-- The gauge interpretation's relation for v, (S/S_E)^2 m_e with S = 36^3 - 3, the charged unit's rival interpretation under the
site rule (A8), against v taken from G_F, 246.219 65 GeV: with CODATA 2022's m_e = 0.510 998 950 69 MeV it lies 0.62% to
0.63% above it. The paper's own relation, with the charged unit 36^3 - 4^2, is `v_relation_charged_unit`. -/
theorem v_relation_site_rule :
    24621965 * 10062 * (electron * electron) * 10 ^ 5 < held * held * 51099895069 ∧
    held * held * 51099895069 < 24621965 * 10063 * (electron * electron) * 10 ^ 5 := by decide +kernel

/-- The other rival interpretation: with the per-copy unit, 36^3 - 11, the relation lies 0.59% to 0.60% above v. -/
theorem v_relation_per_copy :
    24621965 * 10059 * (electron * electron) * 10 ^ 5 < heldPerCopy * heldPerCopy * 51099895069 ∧
    heldPerCopy * heldPerCopy * 51099895069 < 24621965 * 10060 * (electron * electron) * 10 ^ 5 := by decide +kernel

/-- The paper's relation for v, (S/S_E)^2 m_e with the charged unit S = 36^3 - 4^2 (A9), against v taken from G_F,
246.219 65 GeV: with CODATA 2022's m_e = 0.510 998 950 69 MeV it lies 0.56% to 0.57% above it, before the vacuum's
cloud carries it to G_F's footing (Sec. S17, Mass). -/
theorem v_relation_charged_unit :
    24621965 * 10056 * (electron * electron) * 10 ^ 5 < charged * charged * 51099895069 ∧
    charged * charged * 51099895069 < 24621965 * 10057 * (electron * electron) * 10 ^ 5 := by decide +kernel

theorem main :
    ([2, 3, 6].all (fun k => decide (root k * root k ≤ k * scale * scale) &&
      decide (k * scale * scale < (root k + 1) * (root k + 1))) = true) ∧
    (decLt (1370359991770 + 105) 10 alphaInvNum (bracket numer).2 = true ∧
      ltDec alphaInvNum (bracket numer).1 (1370359991770 + 147) 10 = true) ∧
    (decLt (18361526734260 + 96) 10 (bracket protonNum).1 protonDen = true ∧
      ltDec (bracket protonNum).2 protonDen (18361526734260 + 128) 10 = true) :=
  ⟨root_brackets, alpha_inverse_against_codata, proton_electron_against_codata⟩

end Values

end ChainTheory
