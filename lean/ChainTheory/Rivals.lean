import ChainTheory.Values

/- ChainTheory.Rivals: Part U, the runner-up counts: what other answers would give for alpha(0) and the leptons.
   Checks the rival numbers of Sec. S15 (Couplings), Sec. S17 (Mass), and the table "The alternatives" of Sec. S41 (Inputs). -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part U. The runner-up counts -/

/-!
What this part checks: that the numbers which the paper prints for other answers follow from those answers, on the same records
(Part A) and the same networks (Part B) as its own.
(U1) alpha(0). The readout is a sum over the 172 records, each by the root of its ways, over the ways of the two measured links and of the
  unmeasured one. Other choices of the records, of their weights, or of the unmeasured link give other values of 1/alpha(0).
(U2) The leptons. S_1 is the measure less the strike, times three for each hub whose label stays open. Other
  answers about the hubs, or about the dock links, give other ratios of the masses.
The rival for G stands in Part T (`Gravity.newton_no_measurement_shut`). That an answer belongs to an interpretation, and that the
interpretation fails, is argued in the paper.
A value is printed as the paper prints it: `Prints x d r` says that the number x, given by its bracket or as a fraction, is r to d
decimals.
-/

namespace Rivals

open Coupling

/-! ## U1. The strength of light -/

/-- A record with the number of its ways, at the paper's object. -/
def ways (r : Rec) : Nat := kOf 3 objectWorld objectTwoPoint r
/-- The measurements that the observables of a record stand at: slots 0 and 1 are the two ends of the first measured link, 2 and 3 of the
second. -/
def measurementsOf (r : Rec) : List Nat := ((r.form.headD (0, [])).2 |> letterSlots).map (· / 2)
/-- Both observables stand at the two ends of one measured link. -/
def onOneLink (r : Rec) : Bool :=
  match letterSlots (r.form.headD (0, [])).2 with | [a, b] => a / 2 == b / 2 | _ => false
/-- A commutator record: one observable at each of the two qubits, by the orders of two. -/
def fromAnOrder (r : Rec) : Bool := (letterSlots (r.form.headD (0, [])).2).length == 1

/-- The sum over some records of the roots of their weights, in Z[sqrt 2, sqrt 3]. -/
def total (rs : List Rec) (w : Rec → Nat) : Values.R4 := Values.ofTerms (rs.foldl (fun acc r => addRoot (w r) acc) [])
/-- N over that sum, printed to d decimals as r: from the brackets of the roots, r - 1/2 <= 10^d N/sum < r + 1/2. -/
def PrintsInverse (N : Nat) (x : Values.R4) (d r : Nat) : Prop :=
  0 < (Values.bracket x).1 ∧
  (2 * r - 1 : Int) * (Values.bracket x).2 ≤ 2 * 10 ^ d * N * Values.scale ∧
  2 * 10 ^ d * N * Values.scale < (2 * r + 1 : Int) * (Values.bracket x).1
instance (N : Nat) (x : Values.R4) (d r : Nat) : Decidable (PrintsInverse N x d r) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def all : List Rec := recs 3 2
def ours : Values.R4 := total all ways
def N : Nat := readoutDim objectWorld objectTwoPoint

/-- The paper's own answer, by the same road: the sum of the 172 roots over 24 * 36^2, 1/137.036. -/
theorem our_answer : ours = ⟨79, 48, 42, 3⟩ ∧ N = 31104 ∧ PrintsInverse N ours 3 137036 := by decide +kernel

/-- Two observables at any two of the four ends. If an observable had to stay on the link of its own measurement, the 48 products that stand
on one measured link would fall away, and 1/alpha(0) would be 184.0, or 192.4 without the three records that come from an order. -/
theorem letters_on_their_own_link :
    ((products 3 2).filter fun a => match letterSlots a with | [s, t] => s / 2 == t / 2 | _ => false).length = 48 ∧
    (products 3 2).length = 169 ∧
    PrintsInverse N (total (all.filter fun r => !onOneLink r) ways) 1 1840 ∧
    PrintsInverse N (total (all.filter fun r => !onOneLink r && !fromAnOrder r) ways) 1 1924 := by decide +kernel

/-- Light that crosses the ways of a record not at all, or there and back as a mass does: 180.8 and 97.5. -/
theorem other_passings :
    PrintsInverse N (total all fun _ => 1) 1 1808 ∧ (all.map ways).foldl (· + ·) 0 = 319 ∧
    2 * 975 * 319 - 319 ≤ 2 * 10 * N ∧ 2 * 10 * N < 2 * 975 * 319 + 319 := by decide +kernel

/-- With the three sums of the qubits' orders among the records, at one way each: 135.2. -/
theorem sums_too : PrintsInverse N (Values.R4.add ours (Values.R4.ofInt 3)) 1 1352 := by decide +kernel

/-- Another unmeasured link, with the same records: none, one to a qutrit, one to a ququart, or two to qubits. 5.7, 365, 685, and 3289. -/
theorem another_third_link :
    PrintsInverse (36 * 36) ours 1 57 ∧ PrintsInverse (armDim false 3 3 * (36 * 36)) ours 0 365 ∧
    PrintsInverse (armDim false 3 4 * (36 * 36)) ours 0 685 ∧
    PrintsInverse (armDim false 3 2 * armDim false 3 2 * (36 * 36)) ours 0 3289 := by decide +kernel

/-- The unmeasured link counted whole, 36 in place of 24, or with its trace alone taken out: 205.6 and 199.8. -/
theorem closed_letters_in : PrintsInverse (36 * 36 * 36) ours 1 2056 ∧ PrintsInverse (35 * 36 * 36) ours 1 1998 := by decide +kernel

/-- Six colors beside each record: 22.8. Twice and half as many crossings to a hop: 68.5 and 274. -/
theorem beside_and_between :
    PrintsInverse N (Values.R4.smul 6 ours) 1 228 ∧ PrintsInverse N (Values.R4.smul 2 ours) 1 685 ∧
    PrintsInverse (2 * N) ours 0 274 := by decide +kernel

/-! ## U2. The leptons -/

/-- The square of a over b, printed to d decimals as r. -/
def PrintsSquare (a b d r : Nat) : Prop := (2 * r - 1) * b ^ 2 ≤ 2 * 10 ^ d * a ^ 2 ∧ 2 * 10 ^ d * a ^ 2 < (2 * r + 1) * b ^ 2
instance (a b d r : Nat) : Decidable (PrintsSquare a b d r) := inferInstanceAs (Decidable (_ ∧ _))

/-- The ways of the links that no measurement fixes, and the hubs whose labels stay open, on the electron, the muon, and the tau. -/
def links (w : Leptons.Network) : Nat := w.measure - w.strike
def open' (w : Leptons.Network) (dock : Nat) : Nat := w.unpassed dock
def ladder : List (Leptons.Network × Nat) := [(Leptons.networkE, 7), (Leptons.networkM, 11), (Leptons.networkT, 15)]
/-- A network's ways if each open hub had c choices. -/
def withChoices (c : Nat) : List Nat := ladder.map fun p => links p.1 * c ^ open' p.1 p.2

/-- The paper's own answer: three choices, so 67, 963, and 3969 ways, and at leading order m_mu/m_e = 206.6. -/
theorem our_ladder : withChoices 3 = [67, 963, 3969] ∧ PrintsSquare 963 67 1 2066 := by decide +kernel

/-- An open hub with no choice, or with two: m_mu/m_e is 2.55 and 40.8. -/
theorem other_choices :
    withChoices 1 = [67, 107, 147] ∧ PrintsSquare 107 67 2 255 ∧
    withChoices 2 = [67, 428, 1176] ∧ PrintsSquare 428 67 1 408 := by decide +kernel

/-- Labels that two measurements fix by whichever (2,4) links they come leave one hub of the muon open: 22.95. A label that is fixed only as
a link is leaves the electron's open too: 201 ways, and again 23. -/
theorem other_measurements : links Leptons.networkM * 3 = 321 ∧ PrintsSquare 321 67 2 2295 ∧
    links Leptons.networkE * 3 = 201 ∧ PrintsSquare 963 201 0 23 := by decide +kernel

/-- Dock links that stay open: 79, 1053, and 4185 ways, and m_mu/m_e = 178, m_tau/m_e = 2806. With the electron's label open as well, 237
ways, and 19.7. -/
theorem open_docks :
    ladder.map (fun p => p.1.measure * 3 ^ open' p.1 p.2) = [79, 1053, 4185] ∧ PrintsSquare 1053 79 0 178 ∧ PrintsSquare 4185 79 0 2806 ∧
    Leptons.networkE.measure * 3 = 237 ∧ PrintsSquare 1053 237 1 197 := by decide +kernel

/-- A way at the one dock counted only with the like way at the other: the count is S_1 and not its square, and m_mu/m_e is 14.4. -/
theorem like_ways_alone : (2 * 144 - 1) * 67 ≤ 2 * 10 * 963 ∧ 2 * 10 * 963 < (2 * 144 + 1) * 67 := by decide

theorem main :
    (ours = ⟨79, 48, 42, 3⟩ ∧ PrintsInverse N ours 3 137036) ∧
    (PrintsInverse N (total (all.filter fun r => !onOneLink r) ways) 1 1840 ∧ PrintsInverse N (total all fun _ => 1) 1 1808) ∧
    (withChoices 3 = [67, 963, 3969] ∧ withChoices 1 = [67, 107, 147] ∧ withChoices 2 = [67, 428, 1176]) :=
  ⟨⟨our_answer.1, our_answer.2.2⟩, ⟨letters_on_their_own_link.2.2.1, other_passings.1⟩, ⟨our_ladder.1, other_choices.1, other_choices.2.2.1⟩⟩

end Rivals

end ChainTheory
