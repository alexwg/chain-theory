import ChainTheory.Algebra

/- ChainTheory.LedgerRows: Part O, the rows of the input tables. Written by make_ledger.py; do not edit by hand.
   Holds Sec. S41 (Inputs): Tables "Every step" and "The same physics in the Standard Model"; the sums are in Ledger. -/

set_option autoImplicit false

namespace ChainTheory
namespace Ledger

/-- A step of the theory: the input that pays for it, by its place in the paper's table of inputs (the last number
stands for none), the number of its answers and its printed price, and the same two for the step as an assumption.
A price is log2 of a number of answers, printed in hundredths of a bit. -/
structure Step where
  input : Nat
  answers : Nat
  price : Nat
  rivals : Nat
  refused : Nat

/-- The paper's table of inputs: its printed prices, in hundredths, for pairs, differ, light, size, rings, closed = whole, end. -/
def printedInputs : List Nat := [100, 200, 232, 100, 100, 332, 100]

/-- Every step that has a price, in the printed order. -/
def steps : List Step := [
  -- The postulate, the pairs
  ⟨0, 2, 100, 2, 100⟩,  -- at every boundary, a chance is a share of the ways of its pairs
  ⟨7, 1, 0, 2, 100⟩,  -- everything is made of one kind of building block, the pairs
  ⟨7, 1, 0, 2, 100⟩,  -- a bounded region contains finitely many pairs
  ⟨7, 1, 0, 2, 100⟩,  -- the pairs are maximally entangled
  ⟨7, 1, 0, 2, 100⟩,  -- any finite dimension is allowed
  ⟨7, 1, 0, 2, 100⟩,  -- a building block has two ends
  ⟨7, 1, 0, 2, 100⟩,  -- pairs share their ends, and the vacuum contains qubits, qutrits, and ququarts
  ⟨7, 1, 0, 8, 300⟩,  -- every change is made of pairs
  ⟨1, 4, 200, 32, 500⟩,  -- distinguished and weighted only by swapping, the second clause
  ⟨2, 5, 232, 5, 232⟩,  -- a number that no count gives is the one at which swaps find the most
  -- Quantum theory from the pairs
  ⟨7, 1, 0, 2, 100⟩,  -- given its records, a whole is pure
  ⟨7, 1, 0, 2, 100⟩,  -- a finest outcome leaves one of the ways
  ⟨7, 1, 0, 2, 100⟩,  -- what an entangled pair is before quantum theory
  ⟨7, 1, 0, 2, 100⟩,  -- qudits together are a system, of the product of their dimensions
  ⟨7, 1, 0, 2, 100⟩,  -- systems are uniform and symmetric
  ⟨7, 1, 0, 2, 100⟩,  -- composites are self-dual
  -- Fields and spacetime
  ⟨7, 1, 0, 16, 400⟩,  -- between records, swaps add up to local fields
  ⟨7, 1, 0, 2, 100⟩,  -- the records lie as a sprinkling, and empty space has them too (no counted value uses the second)
  ⟨7, 1, 0, 1, 0⟩,  -- records are what is sprinkled
  ⟨7, 1, 0, 1, 0⟩,  -- the path of a body carries its momentum
  ⟨7, 1, 0, 2, 100⟩,  -- Feynman's rules, the running, and lattice QCD
  ⟨7, 1, 0, 2, 100⟩,  -- only qubit pairs carry an interval
  -- Gravity and the unit
  ⟨7, 1, 0, 16, 400⟩,  -- the area law at every local horizon
  ⟨7, 1, 0, 2, 100⟩,  -- its surfaces are the local causal horizons
  ⟨7, 1, 0, 1, 0⟩,  -- the light cone on which the geometry takes an outcome, a rule that we add
  ⟨7, 1, 0, 4, 200⟩,  -- its source is the surprisal against the ground state
  ⟨7, 1, 0, 9, 317⟩,  -- one bit is the unit of scale
  ⟨7, 1, 0, 2, 100⟩,  -- a cut's bits are those of the pairs that it severs
  ⟨7, 1, 0, 1, 0⟩,  -- surprisal is the mean of - log_2 rho
  ⟨7, 1, 0, 8, 300⟩,  -- the vacuum grows with the volume
  -- Cosmology
  ⟨7, 1, 0, 3, 158⟩,  -- the last photon's path starts at the electron's count, all its waves alike
  ⟨5, 2, 100, 8, 300⟩,  -- to an uninterrupted measurement, each way through a body is one pair outside it
  ⟨7, 1, 0, 16, 400⟩,  -- the final horizon is as large as one photon can measure
  ⟨7, 1, 0, 2, 100⟩,  -- every severed bit counts alike
  ⟨7, 1, 0, 9, 317⟩,  -- no horizon contains both units of B-L of a closing
  ⟨7, 1, 0, 4, 200⟩,  -- no closing comes before the end of inflation
  ⟨7, 1, 0, 4, 200⟩,  -- the relic's weight is a share of the horizon's ways
  ⟨7, 1, 0, 3, 158⟩,  -- a closing leaves no sterile network
  ⟨7, 1, 0, 3, 158⟩,  -- when a perturbation is recorded
  ⟨7, 1, 0, 3, 158⟩,  -- the tick is what condenses
  ⟨7, 1, 0, 7, 281⟩,  -- the formula of inflation's plateau
  ⟨7, 1, 0, 2, 100⟩,  -- inflation starts early, from a wave at rest with at most 22 bits to a quantum
  ⟨7, 1, 0, 64, 600⟩,  -- where it ended, and that all of its energy is heat
  ⟨7, 1, 0, 6, 258⟩,  -- the zero of the plateau, fixed by the sphere of a relic
  ⟨7, 1, 0, 9, 317⟩,  -- the size of the field, one quantum for each e-fold
  ⟨6, 2, 100, 60, 591⟩,  -- the ticks condense once, and each placement takes one closing
  ⟨7, 1, 0, 5, 232⟩,  -- a closing leaves matter or a relic, and all their ways count alike
  ⟨7, 1, 0, 7, 281⟩,  -- the relic's price takes no dressing
  ⟨7, 1, 0, 6, 258⟩,  -- a body that no insertion reaches is priced on the space of the ends at which light is measured
  ⟨7, 1, 0, 108, 675⟩,  -- the excess of matter, one unit of B-L of one sign to a closing
  ⟨7, 1, 0, 6, 258⟩,  -- w=-1, and adiabatic perturbations
  -- The strengths of the forces
  ⟨3, 2, 100, 56, 581⟩,  -- a closed qubit responds at its own place, and opens at the price of its bits
  ⟨7, 1, 0, 2, 100⟩,  -- its levels are never measured
  ⟨7, 1, 0, 2, 100⟩,  -- it meets a field by its ends alone
  ⟨7, 1, 0, 21, 439⟩,  -- light passes once in a crossing
  ⟨7, 1, 0, 120, 691⟩,  -- the weight of a record that an interchange returns
  ⟨7, 1, 0, 40, 532⟩,  -- the object of alpha has three links, and its two observables stand at any two of four ends
  ⟨7, 1, 0, 5, 232⟩,  -- an unmeasured arm counts 24
  ⟨7, 1, 0, 3, 158⟩,  -- alpha(0) is evaluated at k^2=0
  ⟨7, 1, 0, 42, 539⟩,  -- one coupling at M_a
  ⟨7, 1, 0, 8, 300⟩,  -- the scheme is MS
  ⟨7, 1, 0, 3, 158⟩,  -- the strong phase
  ⟨7, 1, 0, 1, 0⟩,  -- Delta alpha_had at M_Z, by QCD at our values
  -- Masses and their clouds
  ⟨7, 1, 0, 199, 764⟩,  -- what S_1 counts
  ⟨7, 1, 0, 12, 358⟩,  -- a mass counts its ways
  ⟨7, 1, 0, 10, 332⟩,  -- an open label of a hub counts three
  ⟨7, 1, 0, 3, 158⟩,  -- two measurements fix a hub's label together
  ⟨7, 1, 0, 45, 549⟩,  -- how much of its photon cloud a lepton's count includes
  ⟨5, 5, 232, 5, 232⟩,  -- swaps find bodies and light whole, each way across at one price
  ⟨7, 1, 0, 2, 100⟩,  -- what the count of a body found at rest leaves out
  ⟨7, 1, 0, 4, 200⟩,  -- a cloud's constant adds to the logarithm
  ⟨7, 1, 0, 12, 358⟩,  -- a cutoff keeps each state of light whole or not at all
  ⟨7, 1, 0, 12, 358⟩,  -- the unit of a charged mass leaves out 4^2
  ⟨7, 1, 0, 2, 100⟩,  -- no length enters a count
  ⟨7, 1, 0, 6, 258⟩,  -- an insertion lies at m_H
  ⟨7, 1, 0, 3, 158⟩,  -- lambda_H(M_a)=0
  -- The proton
  ⟨7, 1, 0, 7, 281⟩,  -- the price of a nucleon's mass
  ⟨7, 1, 0, 2, 100⟩,  -- the junction's count is the proton's
  ⟨7, 1, 0, 6, 258⟩,  -- at a junction, the ways of its string multiply those of its records
  ⟨7, 1, 0, 3, 158⟩,  -- the holonomy is lost from both factors S_1
  ⟨7, 1, 0, 13, 370⟩,  -- one photon at a slot
  ⟨7, 1, 0, 16, 400⟩,  -- what photons record at a junction
  ⟨7, 1, 0, 4, 200⟩,  -- a count is averaged as a count
  ⟨7, 1, 0, 2, 100⟩,  -- a shared source acts on each copy
  -- The quarks
  ⟨4, 2, 100, 4, 200⟩,  -- two orders that differ by a phase are two networks
  ⟨7, 1, 0, 12, 358⟩,  -- what a passing record fixes, and the clock of an open order
  ⟨7, 1, 0, 9, 317⟩,  -- the open color of the first down quark
  ⟨7, 1, 0, 5, 232⟩,  -- the share 8/9 enters whole
  ⟨7, 1, 0, 4, 200⟩,  -- the records of a share weigh alike
  ⟨7, 1, 0, 9, 317⟩,  -- the label's weight enters by its root
  ⟨7, 1, 0, 8, 300⟩,  -- a carried link's weight
  ⟨7, 1, 0, 3, 158⟩,  -- the open color enters once
  ⟨7, 1, 0, 5, 232⟩,  -- which colors stand in masses and in off-diagonal entries
  ⟨7, 1, 0, 5, 232⟩,  -- the hub exchange is undressed
  ⟨7, 1, 0, 7, 281⟩,  -- the price of an off-diagonal entry
  ⟨7, 1, 0, 5, 232⟩,  -- one exchange to an entry
  ⟨7, 1, 0, 5, 232⟩,  -- the top's string has nine ways
  ⟨7, 1, 0, 2, 100⟩,  -- the top's string is open
  ⟨7, 1, 0, 16, 400⟩,  -- where a quark's color cloud ends
  ⟨7, 1, 0, 6, 258⟩,  -- where a quark's photon cloud ends
  -- The neutrinos
  ⟨7, 1, 0, 32, 500⟩,  -- the ring's turn goes one way
  ⟨7, 1, 0, 2, 100⟩,  -- the up quarks' operators turn in the sense of the rings
  ⟨7, 1, 0, 7, 281⟩,  -- the ring's weight kappa is a chance
  ⟨7, 1, 0, 5, 232⟩,  -- the dressing of the ring's channel
  ⟨7, 1, 0, 5, 232⟩,  -- the unmeasured swap of the neutrinos
  ⟨7, 1, 0, 9, 317⟩,  -- the neutral networks share the least count
  ⟨7, 1, 0, 3, 158⟩,  -- their count lies at M_a
  ⟨7, 1, 0, 3, 158⟩,  -- their two insertions have one order
  -- Measurements, changes, and bodies
  ⟨7, 1, 0, 3, 158⟩,  -- which links a measurement can fix
  ⟨7, 1, 0, 3, 158⟩,  -- a swap counts until it is undone
  ⟨7, 1, 0, 2, 100⟩,  -- an end keeps its orientation
  ⟨7, 1, 0, 2, 100⟩,  -- the W's unit leaves the qutrit
  ⟨7, 1, 0, 6, 258⟩,  -- the vacuum contains every kind of body that a carrier touches
  ⟨7, 1, 0, 3, 158⟩,  -- no two qudits share two links
  ⟨7, 1, 0, 3, 158⟩,  -- the core is one ring, of links of rank three
  ⟨7, 1, 0, 2, 100⟩,  -- one body is one dark piece, also when it is measured
  ⟨7, 1, 0, 2, 100⟩,  -- no loops beyond the core's and the hubs'
  ⟨7, 1, 0, 2, 100⟩,  -- one law fixes which dock of a body is the weak one, by the ring alone
  ⟨7, 1, 0, 2, 100⟩,  -- where a quark holds its color
  ⟨7, 1, 0, 2, 100⟩,  -- one change of basis acts alike on a qudit's copies
  ⟨7, 1, 0, 2, 100⟩,  -- what a record is
  ⟨7, 1, 0, 2, 100⟩,  -- a field is normalized to its particle
  ⟨7, 1, 0, 64, 600⟩  -- the names of the Glossary and of the section labeled particle
  ]

/-- The reference theories: the printed bits of each row, in hundredths, by block. -/
def referenceBlocks : List (List Nat) := [
  -- The assumptions
  [300,  -- quantum mechanics: states, composition, the Born rule, unitary evolution, measurement
   300,  -- quantum field theory: fields on a continuum, locality, spin and statistics, renormalizatio
   100,  -- the Standard Model as a gauge theory with the Higgs mechanism
   100,  -- general relativity: a Lorentzian metric obeying Einstein's equation, its manifold priced w
   0],  -- the neutrinos' mass type (Majorana by the Weinberg operator) (derived)
  -- The discrete structure
  [200,  -- the gauge algebra
   0,  -- the global form, the Z_6 quotient
   158,  -- the fermions' representations and hypercharges
   200,  -- three generations
   100,  -- one Higgs doublet, Y=1/2
   100],  -- spacetime's dimension, four
  -- The measured parameters, at their precision
  [3160,  -- 1/ alpha
   980,  -- sin^2 theta_W(M_Z)
   158,  -- theta-bar (degrees)
   915,  -- m_H
   1447,  -- alpha_G=Gm_e^2
   2089,  -- v
   603,  -- alpha_s(M_Z) (an input of the reference alone)
   2442,  -- m_ mu/m_e
   1327,  -- m_ tau/m_e
   605,  -- m_s (MeV)
   704,  -- |V_us| (direct)
   397,  -- |V_cb| (direct)
   360,  -- |V_ub| (direct)
   503,  -- gamma (degrees)
   395,  -- m_u (MeV, 2 GeV)
   507,  -- m_d (MeV, 2 GeV)
   714,  -- m_c(m_c) (GeV)
   845,  -- m_b(m_b) (GeV)
   720,  -- the top's pole mass (GeV)
   454,  -- sin^2 theta_12
   430,  -- sin^2 theta_13
   392,  -- sin^2 theta_23
   154,  -- delta (degrees)
   528,  -- Delta m^2_21
   594],  -- Delta m^2_31
  -- LambdaCDM, its parameters at their precision and its assumptions
  [622,  -- omega_b
   564,  -- omega_c
   1071,  -- 100 theta_*
   513,  -- A_s
   684,  -- n_s
   100,  -- cold dark matter: a cold, collisionless species outside the Standard Model
   200,  -- the background: homogeneous, isotropic and spatially flat
   258,  -- the initial conditions: adiabatic and Gaussian, a power law in A_s and n_s
   0,  -- w=-1, Lambda general relativity's constant (derived)
   0]  -- the conventions: sum m_ nu=0.06 eV in one state, and an instantaneous reionization
  ]

/-- Their printed subtotals. -/
def referenceSubtotals : List Nat := [800, 758, 21423, 4012]

end Ledger
end ChainTheory
