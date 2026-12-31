import ChainTheory.Coupling
import ChainTheory.Nets

/- ChainTheory.Price: Part S, the price of an off-diagonal entry (`step` in the names here), counted on the coupling's measured ends.
   Checks Sec. S17 (Mass, Lemma "The price of an off-diagonal entry"). -/

set_option autoImplicit false

namespace ChainTheory
namespace Price

open Coupling

/-! ## The price of an off-diagonal entry, counted as the charged unit is (Lemma "The price of an off-diagonal entry") -/

/-!
Part A's section A9 counts what the stored outcome of a charged mass and the measurement at its weak dock fix together, the operators on two
qubits of the measured ends with the state held, by a Gram rank (`Coupling.fixed_together`). Here the exchange of an entry fixes the singlet
dock's qubit as well, the other measurement's far copy, and the same count is made on the three. That the exchange fixes this qubit is the
lemma's step, not Lean's.
-/

/-- The three qubits' copies: the two docks' (the measurements' far copies) and the dark doublet's. -/
def fixedCopies (w : World) (t : TwoPoint) : List Nat := [dockCopy 0, dockCopy 1, doubletCopy w t]
/-- The operators on one copy, and the trace pairings of two of them. -/
def opsAt (w : World) (t : TwoPoint) (c : Nat) : List (Mat Int) := opBasis ((armCopies w t).getD c (0, 0)).2
def pairing (w : World) (t : TwoPoint) (c i j : Nat) : Int :=
  dotZ (((opsAt w t c).getD i []).flatten) (((opsAt w t c).getD j []).flatten)
/-- The conditions that keep the three qubits' state, one for each product of one operator at each copy. The trace pairing of two
products is the product of the three pairings. -/
def conditions (w : World) (t : TwoPoint) : List (Nat × Nat × Nat) :=
  (List.range (opsAt w t (dockCopy 0)).length).flatMap fun i => (List.range (opsAt w t (dockCopy 1)).length).flatMap fun j =>
    (List.range (opsAt w t (doubletCopy w t)).length).map fun k => (i, j, k)
def fixedInEntry (w : World) (t : TwoPoint) : Nat := (conditions w t).length
/-- An entry's unit: the space of the measured ends with the state held, less that. -/
def entryUnit (w : World) (t : TwoPoint) : Nat :=
  unitDim w (fun l => l == t.measured1 || l == t.measured2 || l == t.state) (fixedInEntry w t)

/-- The pairings at each of the three copies: 2 for an operator with itself, 0 for two different ones. So the pairing of two products is 8
or 0, their Gram matrix is 8 times the identity, and the conditions are independent: their rank is their number. -/
theorem pairings_diagonal : (fixedCopies objectWorld objectTwoPoint).all (fun c =>
    (List.range 4).all fun i => (List.range 4).all fun j =>
      pairing objectWorld objectTwoPoint c i j == if i = j then 2 else 0) = true := by decide +kernel

/-- Lemma "The price of an off-diagonal entry", the count: the three qubits are three different copies, the conditions on their state are 64
= 4^3, independent by `pairings_diagonal`, and an entry's unit is 36^3 - 4^3. -/
theorem entry_unit : fixedCopies objectWorld objectTwoPoint = [1, 3, 5]
    ∧ fixedInEntry objectWorld objectTwoPoint = 64 ∧ entryUnit objectWorld objectTwoPoint = 36 * 36 * 36 - 64 := by decide +kernel

/-- The entry's gain over a mass's unit, `charged_unit`: each S_1 2915/2912. And the rivals of the text: 3 operators move the third qubit
alone and 45 move it together with the other two; with the 3 alone left out g is 1.0001, with one S_1 alone at the new price 1.0010, with
the whole link of the exchange held (4^2 * 36 operators) 1.024, and with the arm unmeasured 2.25. -/
theorem step_gain :
    chargedUnit objectWorld objectTwoPoint * 2912 = (36 * 36 * 36 - 64) * 2915
    ∧ 64 - 16 = 3 + 45
    ∧ (10001 * 46637 ^ 2 < 10000 * 46640 ^ 2 ∧ 10000 * 46640 ^ 2 < 10002 * 46637 ^ 2)
    ∧ (10010 * 46592 < 10000 * 46640 ∧ 10000 * 46640 < 10011 * 46592)
    ∧ (1024 * (36 ^ 3 - 4 ^ 2 * 36) ^ 2 < 1000 * 46640 ^ 2 ∧ 1000 * 46640 ^ 2 < 1025 * (36 ^ 3 - 4 ^ 2 * 36) ^ 2)
    ∧ 4 * 36 ^ 2 = 9 * 24 ^ 2 := by
  refine ⟨by rw [charged_unit], ?_⟩
  decide +kernel

end Price
end ChainTheory
