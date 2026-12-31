import ChainTheory.Algebra
import ChainTheory.Color
import ChainTheory.Lines
import ChainTheory.Sites
import ChainTheory.Letters
import ChainTheory.Questions
import ChainTheory.Swap
import ChainTheory.QM
import ChainTheory.Spacetime
import ChainTheory.Walk
import ChainTheory.Charge
import ChainTheory.GaugeGroup
import ChainTheory.Leptons
import ChainTheory.Census
import ChainTheory.SwapNetworks
import ChainTheory.Balance
import ChainTheory.Leaves
import ChainTheory.WhichParticles
import ChainTheory.Fusion
import ChainTheory.Coupling
import ChainTheory.Rules
import ChainTheory.Pairs
import ChainTheory.Weights
import ChainTheory.Bounds
import ChainTheory.Means
import ChainTheory.Records
import ChainTheory.Motion
import ChainTheory.Kept
import ChainTheory.Insertions
import ChainTheory.Mirrors
import ChainTheory.Rings
import ChainTheory.Planes
import ChainTheory.Even
import ChainTheory.Found
import ChainTheory.Apart
import ChainTheory.Shares
import ChainTheory.Koide
import ChainTheory.Nets
import ChainTheory.Qubits
import ChainTheory.Frames
import ChainTheory.Steps
import ChainTheory.Passings
import ChainTheory.Witness
import ChainTheory.QubitRecords
import ChainTheory.Price
import ChainTheory.Measurements
import ChainTheory.Lemmas
import ChainTheory.Neutrinos
import ChainTheory.Quarks
import ChainTheory.Values
import ChainTheory.Cosmology
import ChainTheory.Muon
import ChainTheory.Gravity
import ChainTheory.Rivals
import ChainTheory.Inputs
import ChainTheory.LedgerRows
import ChainTheory.Ledger

/- ChainTheory: the top module. It joins the parts' main theorems in one, `ChainTheory.main`.
   README.md says how to build the library and how long it takes, which section each module checks, and which statement each
   theorem proves. -/

set_option autoImplicit false

namespace ChainTheory

/-!
A Lean 4 check of many of the finite and exact steps of "The Standard Model, Gravity, and Cosmology from Entangled Pairs" and
its Supplemental Material. Core Lean only: no Mathlib, nothing imported but the library's own modules, no `sorry`, no axiom of our
own, no native code; finite checks use `decide +kernel`. The theorems say that results follow from the definitions in these
modules. That the postulate asks for these definitions is argued in the paper, and no theorem here proves it.
-/

/-- The parts' main theorems together, with those of sections A9, C9, I7, and I8 and Part F's relation at the charged unit. -/
theorem main :
    type_of% Coupling.main ∧
    type_of% Leptons.main ∧
    type_of% Swap.main ∧
    type_of% Balance.main ∧
    type_of% Charge.main ∧
    type_of% Values.main ∧
    type_of% Muon.main ∧
    type_of% GaugeGroup.main ∧
    type_of% Color.main ∧
    type_of% QM.main ∧
    type_of% Spacetime.main ∧
    type_of% Quarks.main ∧
    type_of% Neutrinos.main ∧
    type_of% Leaves.main ∧
    type_of% Walk.main ∧
    type_of% Ledger.main ∧
    type_of% Fusion.main ∧
    type_of% Cosmology.main ∧
    type_of% @Inputs.main ∧
    type_of% Lemmas.main ∧
    type_of% Gravity.main ∧
    type_of% Rivals.main ∧
    type_of% Coupling.fixed_together ∧
    type_of% Coupling.charged_unit ∧
    type_of% Swap.contact_solutions ∧
    type_of% Swap.hub_contact ∧
    type_of% Swap.color_qutrit_contact ∧
    type_of% Swap.none_empty_needed ∧
    type_of% QM.absorbing_ends ∧
    type_of% QM.ghz_remainder ∧
    type_of% QM.ghz_effect_no_pairing ∧
    type_of% QM.relay_parity ∧
    type_of% Values.v_relation_charged_unit :=
  ⟨Coupling.main, Leptons.main, Swap.main, Balance.main, Charge.main, Values.main, Muon.main, GaugeGroup.main, Color.main, QM.main,
    Spacetime.main, Quarks.main, Neutrinos.main, Leaves.main, Walk.main, Ledger.main, Fusion.main, Cosmology.main,
    @Inputs.main, Lemmas.main, Gravity.main, Rivals.main,
    Coupling.fixed_together, Coupling.charged_unit, Swap.contact_solutions, Swap.hub_contact, Swap.color_qutrit_contact,
    Swap.none_empty_needed, QM.absorbing_ends, QM.ghz_remainder, QM.ghz_effect_no_pairing, QM.relay_parity,
    Values.v_relation_charged_unit⟩

end ChainTheory
