# ChainTheory, the Lean part

A Lean 4 check of many of the finite and exact steps of *The Standard Model, Gravity, and Cosmology from Entangled Pairs* and its
Supplemental Material (Sec. S45, Formalization).

What it shows is that the results follow from the definitions in these modules. That the paper's postulate asks for these definitions is
argued in the paper, and no theorem here proves it. A step that the paper reasons is left out, or it stands in a theorem as a hypothesis
with its own name (`Inputs`, Part R).

## Build

You need Lean 4.35.0, which `lean-toolchain` names, and Python 3 for the scripts. The library uses Lean's core library alone: no Mathlib, no
imports but its own modules, no `sorry`, no axiom declarations, and no native code. Finite checks use `decide +kernel`, so Lean's kernel
computes them.

```
./build.sh                  one module at a time, then the axiom report, axioms_report.txt
./build.sh --parallel       the same by `lake build`, modules side by side where their imports allow
python3 audit.py            the rules below, over every module
```

`./build.sh` takes about 20 minutes of one processor's time. Each module is a Lean process of its own, so 3 GB of free memory are enough. The largest
needs 2515 MB. `lake build` is faster and needs the memory of all modules that run at once.

## The modules

In the order of the paper, as far as the imports allow. `ChainTheory.lean` joins the parts' main theorems in one, `ChainTheory.main`.
`module_map.tsv` gives the module of every declaration.

Some names use a shorter word than the paper. A `letter` is an operator or an observable at an end, `RestLetter` the matrix beta,
`firstPower` S_1, `register` the space of the measured ends, `Frame` a change of basis, `strand` a level, `relay` an intermediate qubit,
`inleg` a hub's (3,4) link, `track` a path, and `mirror` the conjugate of a body. In `Coupling`, an `exchange` is an interchange and a
`sector` an eigenspace. In `Walk`, a `tick` is a hop. In `Price` and `Quarks`, a `step` is an off-diagonal entry. A `tie` is a singlet at
a shared qudit in `Fusion` and a draw in `Leptons`.

| module | what it checks | where in the paper | imports | s | MB |
|---|---|---|---|---|---|
| `Algebra` | Part 0, exact arithmetic: integers, matrices, rank, rationals, and the parts' number systems | No section of its own: every other module computes in it. | — | 1 | 503 |
| `Color` | Part H, color: valence, the adjoint's split, and triality | Sec. S10 (Symmetries) and the valence at color ends of Sec. S4 (Measurement). | Algebra | 24 | 1028 |
| `Lines` | Part S, operators (`letter` in the names here) on the closed lines of a full qutrit | Sec. S1 (Postulate, Lemma "Closed lines") and Sec. S15 (Couplings, Lemma "Three operators at one site"). | Algebra | 9 | 678 |
| `Sites` | Part S, planes, labels, colors, and ends at one full site | Sec. S20 (Quarks), Sec. S6 (Histories, Lemma "What two swaps share"), and Secs. S15 and S17 (orders and ends). | Lines | 19 | 2107 |
| `Letters` | Part S, the eight operators of a qutrit without a trace (`letter` in the names here) as numbers: one question, four bases | Sec. S20 (Quarks) and Sec. S15 (Couplings, Lemma "Three operators at one site"). | Sites | 39 | 2515 |
| `Questions` | Part S, closed chains of answers, the ring of three, a flip as a swap | Sec. S20 (Quarks, Lemma "Three unbiased questions"), Sec. S4 (Measurement), and Sec. S13 (Generations). | Letters, Color | 72 | 1206 |
| `Swap` | Part C, the swap: what it keeps and what it can change | Sec. S3 (Events, Lemma "What swaps keep") and the rank and the condition at each site of Sec. S11 (Particles). | Algebra | 9 | 678 |
| `QM` | Part I, quantum mechanics from the swap, at ranks 2 to 4 | Sec. S4 (Measurement, Lemma "The swap's outcomes", Theorem "Knowability") and Sec. S3 (Events). | Algebra | 167 | 2378 |
| `Spacetime` | Part J, the interval, SL(2,C), and the massless polarizations | Sec. S7 (Spacetime) and the pairings of Sec. S2 (Lemma "Lorentz group at a qubit end"). | Algebra | 27 | 1355 |
| `Walk` | Part N, the walk of a body: one hop (`tick` in the names here), the step on a sector, the path (`track`) | Sec. S8 (Motion) and Sec. S9 (Fields), as polynomial identities. | Algebra | 32 | 654 |
| `Charge` | Part E, the charges of a generation and the anomaly sums | Sec. S10 (Symmetries) and Sec. S13 (Generations, Proposition "Charges from anomaly freedom"). | Algebra | 1 | 488 |
| `GaugeGroup` | Part G, the gauge group's quotient Z_6 | Sec. S10 (Symmetries), on Part E's charges. | Charge | 1 | 482 |
| `Leptons` | Part B, the lepton networks: their counts, docks, closure, and generations | Secs. S2 (States), S11 (Particles), S13 (Generations), S17 (Mass), and S18 (Charged leptons). | Algebra | 304 | 1804 |
| `Census` | Part S, the enumeration of the bodies: how a count splits over its sites, at every size | the arithmetic of "The enumeration at every size" in Sec. S11 (Particles). | Leptons | 0 | 497 |
| `SwapNetworks` | Part C, continued: the swap on Part B's networks | Sec. S3 (Events) on the networks of Sec. S11 (Particles). | Swap, Leptons | 1 | 481 |
| `Balance` | Part D, maximal balance: how the ends at a site pair | Sec. S13 (Generations, Lemma "Balance"). | Algebra | 2 | 727 |
| `Leaves` | Part M, the charges at a body's leaves | Sec. S13 (Generations, Lemmas "Leaves" and "The weak dock"). | Algebra | 2 | 505 |
| `WhichParticles` | Part S, which networks are particles: the counts behind it, at every size | the arithmetic of "Which particles exist" in Sec. S13 (Generations). | — | 1 | 500 |
| `Fusion` | Part P, fusion: where the slots and the states of qudits agree | the fourth outcome in Sec. S13 (Generations), fusion, which describes two qubits as one ququart. | Algebra | 5 | 944 |
| `Coupling` | Part A, the coupling at zero transfer and the counts from its records | Sec. S15 (Couplings, Theorem "Value") and Sec. S2 (States); its last sections, the counts of Secs. S17 and S22. | Algebra | 213 | 2063 |
| `Rules` | Part S, what a rule for the operators (`letter` in the names here) of an end can be, at every dimension | Sec. S41 (Inputs, Lemma "All or none"). | Lines | 4 | 550 |
| `Pairs` | Part S, swaps find pairs: the full pairs of any two ends are complete | Sec. S3 (Events, Lemma "Swaps find pairs") and the count of Sec. S1 (Postulate, Lemma "What one swap finds"). | Rules | 1 | 502 |
| `Weights` | Part S, weights, sure measurements, finds, and the plateau in counts | Sec. S6 (Histories), Sec. S20 (Quarks), Sec. S27 (Gravity), and Sec. S33 (Inflation). | Rules | 2 | 516 |
| `Bounds` | Part S, like and unlike ways, a bounded region, shared ends, and an odd number of insertions | Sec. S30 (Horizons, Lemma "Like ways") and Sec. S41 (Inputs, Lemmas "Bounded, so finite" and "Shared ends"). | Swap, Rules | 1 | 494 |
| `Means` | Part S, the state that a sure answer leaves: the root of the mean | Sec. S20 (Quarks, Lemma "Root of the mean"). | Rules | 1 | 493 |
| `Records` | Part S, records: the one map that averages over all that no record fixes | the paper's Theorem "Records" and its proof in Sec. S4 (Measurement). | Means | 6 | 533 |
| `Motion` | Part S, a swap of two pairs seen in motion | the paper's Proposition "Motion through a swap" and its proof in Sec. S8 (Motion). | Rules | 12 | 649 |
| `Kept` | Part S, what is kept where nothing records a turn, and what a slow mode meets of a network | the paper's Theorem "Conservation", Lemma "Coupling of the ticks", and Proposition "Equivalence" (Secs. S10 and S27), and Lemma "Coupling at the ends" (Sec. S14). | Records | 5 | 657 |
| `Insertions` | Part S, how many ends of the vacuum a mass term takes | the paper's Lemma "What a count needs", Proposition "One measurement", and Corollary "Every mass" (Secs. S10, S11, and S16). | Kept, Motion | 7 | 554 |
| `Mirrors` | Part S, a body that walks alone reaches past every number of links, and with its conjugate (`mirror` in the names here) it does not | a step behind the paper's Proposition "Conjugates", in Sec. S9 (Fields). | Rules | 3 | 489 |
| `Rings` | Part S, an octet ring of three full qutrits whose turn goes one way is one full site whose operator goes that way | no statement of its own: an identity beside the Lemmas "A ring is one site" and "A turn at a full qutrit" of Sec. S4 (Measurement). | Lines | 40 | 682 |
| `Planes` | Part S, two measured links on any two planes of a qutrit | Sec. S15 (Couplings, Lemma "The count names no plane"). | Rules | 4 | 505 |
| `Even` | Part S, what every change of basis leaves alike: the pair ket, the readout, and a uniform cut (`even` in the names here) | Sec. S2 (States, Theorems "The pair ket and the amplitude level" and "The unique readout") and Sec. S27 (Gravity, Lemma "Every cut of a network is uniform"). | Rules | 5 | 498 |
| `Found` | Part S, what a record fixes, what could be found beside a body, the last horizon, and light on its way | Sec. S6 (Histories, Lemma "Nothing recorded is lost"), Sec. S17 (Mass), Sec. S27 (Gravity, Lemma "Zero is a value"), and Sec. S30 (Horizons). | Means | 3 | 505 |
| `Apart` | Part S, places that a swap could tell apart, two docks alike at rest, parts that share nothing, and parts that are alike | Sec. S2 (States, Lemmas "What a found pair leaves open" and "Alike at rest") and Sec. S6 (Histories, Lemmas "Alike" and "Together or apart"). | Means, Even | 3 | 499 |
| `Shares` | Part S, chances as shares: one number for every network, what few records can give, what can still be undone | Sec. S6 (Histories, Lemmas "One number" and "Shares"), Sec. S27 (Gravity, Lemma "One geometry while it can be undone"), and a step of Sec. S2 (Corollary "Distilling"). | Means | 1 | 492 |
| `Koide` | Part S, Koide's ratio from the counts of the leptons | Sec. S18 (Charged leptons, Lemma "Koide's ratio from counts"). | Means, Leptons | 5 | 578 |
| `Nets` | Part S, nets: where a row ends, once to a hop, the price of an off-diagonal entry | Sec. S15 (Couplings), Sec. S17 (Mass), and Sec. S27 (Gravity). | Weights | 20 | 2358 |
| `Qubits` | Part S, the closed qubit, the two ends of a W, swaps inside and outside | Sec. S15 (Couplings), Sec. S17 (Mass), Sec. S20 (Quarks), and Sec. S30 (Horizons). | Nets | 5 | 738 |
| `Frames` | Part S, what changes of basis (`frame` in the names here) keep at a corner, what found pairs leave, full links | Sec. S41 (Inputs), Sec. S2 (States), Sec. S32 (Beginning), and Sec. S1 (Postulate). | Qubits, Questions | 9 | 836 |
| `Steps` | Part S, open networks, the scheme's constants, ways, swaps that share nothing | Sec. S15 (Couplings), Sec. S20 (Quarks), Sec. S6 (Histories), and Sec. S11 (Particles). | Frames | 31 | 1161 |
| `Passings` | Part S, passings, in at one end and out at another, one swap on one record, what the ends show | Sec. S1 (Postulate), Sec. S15 (Couplings), Sec. S20 (Quarks), and Sec. S4 (Measurement). | Steps | 9 | 823 |
| `Witness` | Part S, the Gaussian rationals meet the hypotheses of `Rules.all_or_none` | that the statement for Sec. S41 (Inputs, Lemma "All or none") is not empty. | Frames | 2 | 506 |
| `QubitRecords` | Part S, the operators on a qubit meet the hypotheses of `Records` | that the statement for the paper's Theorem "Records" is not empty. | Records, Witness | 3 | 510 |
| `Price` | Part S, the price of an off-diagonal entry (`step` in the names here), counted on the coupling's measured ends | Sec. S17 (Mass, Lemma "The price of an off-diagonal entry"). | Coupling, Nets | 1 | 483 |
| `Measurements` | Part S, what measurements find of a hub's label, of light, and of each other | Sec. S17 (Mass, among others Corollary "Whole clouds"), Sec. S22 (Hadrons), and Sec. S26 (Vacuum). | Coupling, Leptons | 11 | 972 |
| `Lemmas` | Part S, its main theorem | Joins the modules of Part S, the finite lemmas of the Supplement and statements of the paper. | Questions, Passings, Witness, Price, Pairs, Measurements, Census, WhichParticles, Bounds, Means, Insertions, Mirrors, Rings, Planes, Even, Found, Apart, Shares, Koide, QubitRecords | 0 | 501 |
| `Neutrinos` | Part L, the neutrinos: the ring's states and the mass matrix | Sec. S19 (Neutrinos). | Algebra | 64 | 1307 |
| `Quarks` | Part K, the quarks: the texture's ingredients, spectrum, and phases | Sec. S20 (Quarks) and Sec. S10 (Symmetries, Proposition "Strong phase"). | Coupling, Price | 20 | 1107 |
| `Values` | Part F, certified values: intervals for 1/alpha(0) and m_p/m_e | Sec. S15 (Couplings), Sec. S17 (Mass), and Sec. S22 (Hadrons). | Coupling, Leptons | 25 | 1600 |
| `Cosmology` | Part Q, cosmology: the integers that uninterrupted measurements take, and two values | Secs. S30 (Horizons), S33 (Inflation), S34 (Dark matter), S35 (Baryogenesis), and S39 (Dark energy). | Coupling, Leptons, Values | 11 | 795 |
| `Muon` | Part F, continued: the muon's mass in units of the electron's, in an interval | Sec. S18 (Charged leptons): the paper's equation for m_mu/m_e, with the electron's polarization at one and two loops. | Cosmology | 2 | 730 |
| `Gravity` | Part T, the size of G: a closed form in alpha(0), in an interval | Sec. S27 (Gravity), Eqs. "G = a/4 ln 2" and alpha(0) [35 + 2 ln(M_a/m_e)] = [1 - alpha(0)^3]^2. | Cosmology, Measurements | 10 | 785 |
| `Rivals` | Part U, the runner-up counts: what other answers would give for alpha(0) and the leptons | the rival numbers of Sec. S15 (Couplings), Sec. S17 (Mass), and the table "The alternatives" of Sec. S41 (Inputs). | Values | 13 | 734 |
| `Inputs` | Part R, the inputs as hypotheses, and what each result needs | Sec. S41 (Inputs) and the logic of the results in the table "What each result of Part R needs". | Coupling, Leptons, Cosmology, Neutrinos, Measurements | 27 | 656 |
| `LedgerRows` | Part O, the rows of the input tables. Written by make_ledger.py; do not edit by hand | Sec. S41 (Inputs): Tables "Every step" and "The same physics in the Standard Model"; the sums are in Ledger. | Algebra | 1 | 484 |
| `Ledger` | Part O, the input tables' sums | Sec. S41 (Inputs) and Sec. S42 (Experiment, bits in and bits out). | LedgerRows | 1 | 495 |

`Report` prints the axioms of every theorem, and `Needs` prints what each result of Part R needs. Neither is a part of the library, and
`lake build` leaves both out.

## Which statement each theorem proves

"Whole" means that every clause is a theorem, for the objects that the statement names. "Part" means that some clauses are, or that a
clause is proved at fewer dimensions than the statement has. The last column says which. The full list, with the labels of the
paper's source, is `statements.tsv`.

<!-- statements: written by statements.py -->

The paper and its Supplement state 221 theorems, propositions, lemmas, and corollaries. Lean proves 36 whole and parts of 117. Of the others, 40 are tested by a script or on small exact cases of the paper, and 28 by neither.

| statement | Lean | theorems, in `ChainTheory` | what they cover or leave out |
|---|---|---|---|
| Proposition 2, Swap | part | `QM.outcomes_orthogonal`, `QM.outcomes_complete`, `QM.swaps`, `QM.absorbing_ends`, `QM.ghz_effect_no_pairing`, `Swap.main` | (i)'s outcomes, at ranks 2 to 4, and what a swap keeps; not that nothing else is a swap, nor (ii) to (iv) |
| Theorem 3, Knowability | part | `QM.envariance` | of (d), that nothing at one end tells a pair's directions apart and that k of m of them weigh k of m, at ranks 2 to 4; not the step from alike to equally likely, nor (a) to (c) |
| Theorem 4, Records | part | `Records.only_one`, `Records.the_average`, `Records.the_mean`, `Records.tower`, `Records.weight`, `QubitRecords.a_qubit_measured` | that there is one map at most, for every algebra of records and at every dimension, and that the average over the changes which no record registers is one; that the projectors of the algebra tell its elements apart is a hypothesis; not that every prediction is made by it |
| Proposition 7, Motion through a swap | whole | `Motion.made_eq`, `Motion.outcome_turns`, `Motion.einstein`, `Motion.chance_concurrence`, `Motion.at_a_link`, `Motion.chances_add_up` |  |
| Lemma 10, The ends | part | `Spacetime.like_ends_sl`, `Spacetime.like_ends_gl`, `Spacetime.ket_bra_gl`, `Color.valence` | the invariants of two ends at d = 2, 3, 4 and of three to five at d = 3 |
| Lemma 11, What a count needs | part | `Insertions.complete`, `Insertions.fewest`, `Insertions.open_color` | which ends a pairing needs, that none begins before the fewest insertions, and one that no insertions complete; not that a count begins there |
| Theorem 12, Conservation | part | `Kept.unrecorded_turn`, `Kept.recorded_range`, `Kept.turned_sum`, `Kept.behind_a_surface` | (i), for turns in equal steps, with the bound that a recorded range leaves, and (ii); that the turned swaps add rests on Theorem "Knowability"(c) |
| Lemma 13, The core | part | `Swap.core_lemma` | a loop of three slots at sites of three levels or more is three qutrits; not the enumeration of loops |
| Proposition 14, Bodies | part | `Leptons.three_generations`, `Leptons.one_doublet` | every filling of the core; not that a body has this core |
| Proposition 15, Spin | whole | `Leptons.spin_half`, `Leptons.rotation_by_two_pi`, `Leptons.rest_letter`, `Leptons.rest_letter_two`, `Leptons.rest_letter_two_exists`, `Leptons.dirac_algebra` |  |
| Proposition 16, Charge | part | `Leptons.charge_register`, `Leptons.commutant_scalar`, `Leptons.join_pairing` | the charge on the measured ends of two docks; not the vertex |
| Proposition 17, One measurement | part | `Insertions.only_majorana`, `Insertions.no_dirac`, `Insertions.second_order`, `Leptons.rest_letter_iff`, `Leptons.body_iff` | the pairings of one dock and the two insertions; not that such a body is measured at one dock |
| Proposition 19, Quark charges | part | `Leaves.rows`, `Charge.quantization`, `Charge.bodies` | the charges and the orientations at the leaves; not that these are the balanced ones, nor where the record runs |
| Proposition 20, Charges from anomaly freedom | whole | `Charge.anomalies`, `Charge.anomaly_free`, `Charge.quantization` |  |
| Corollary 24, Every mass | part | `Insertions.insertions`, `Insertions.boson_masses`, `Insertions.one_higgs`, `Insertions.more_higgs` | the fewest insertions, the masses of the W and the Z at tree level, and the Higgs boson's couplings; not that a count is not zero |
| Proposition 25, Mass identity | part | `Leptons.leading_order`, `Muon.muon_mass`, `Inputs.Result.muon` | the leading order and the number for the muon; the cloud's factor stands as a named step |
| Proposition 26, Strong phase | part | `Quarks.determinants_negative` | the signs of the two determinants |
| Lemma 29, Coupling of the ticks | part | `Kept.ticks`, `Kept.only_closed_ways` | the coupling through the momentum and the angular momentum at the free slots; not the size of the rest |
| Proposition 30, Equivalence | part | `Kept.one_mass`, `Kept.moved_keeps`, `Kept.ticks`, `Leptons.rest_mass` | that the energy at rest is what a momentum carries in motion and what a mode of the ticks couples to, for any parts; the lemmas on carriers are taken from the paper |
| Proposition 32, Final horizon | part | `Cosmology.horizon_pairs`, `Cosmology.lambda_value`, `Cosmology.horizon_bits`, `Inputs.Result.cosmological_constant` | the numbers, and the count with its steps named |
| Lemma S1.3, Closed lines | part | `Lines.closed_lines`, `Frames.falling` | (i) at one full qutrit for any three operators, (iii) up to five ends |
| Lemma S1.5, What a part of the pairs contributes | whole | `Passings.passings`, `Passings.ways_of_links` |  |
| Lemma S1.6, A part enters as a share or by its ways | part | `Steps.ways_add`, `QM.outcomes_orthogonal` | (ii); (i) and (iii) rest on theorems from the books |
| Lemma S1.7, What one swap finds | part | `Leptons.terms`, `Leptons.first_powers`, `Pairs.pairs_distinguished`, `Pairs.complete` | that two ends have d1 d2 pairs which add up to the identity, and the counts; not the rule |
| Lemma S2.20, Lorentz group at a qubit end | part | `Leptons.pair_lorentz`, `Leptons.ket_bra_pairing_scalar`, `Leptons.ket_ket_pairing_zero`, `Leptons.bra_bra_pairing_zero` | the algebra at a qubit; not the double cover nor the ends of rank three and four |
| Corollary S2.16, Passage | part | `Leptons.hub_passes_no_pair`, `Leptons.dressing_by_passage` | at the lepton networks |
| Corollary S2.3, Distilling | part | `Shares.each_weight_is_one`, `Pairs.complete`, `Pairs.chances_add_up`, `QM.outcomes_orthogonal` | that weights which add up to their number and are one at most are each one, and that the full pairs of any two ends add up to the identity; not that the pair which is left is the one that was found |
| Corollary S2.4, A measurement | part | `Coupling.end_rule`, `Coupling.fixesFar_iff_le` | (iii) and (iv) as ranks |
| Corollary S2.5, The known and the commutator records | part | `Coupling.weyl_sign`, `Coupling.commutator_records` | the sign and the three commutator records |
| Lemma S2.7, The gauge transformations of an end | part | `Coupling.matching_group_orders` | the orders 32 and 384 |
| Theorem S2.8, The pair ket and the amplitude level | part | `Even.only_the_pair_ket`, `Even.pair_ket_kept`, `Even.amplitude_level`, `Even.compose` | all clauses at every d from 2 on, for a state that every change of basis leaves as it is; not that what the average leaves, each change leaves |
| Lemma S2.18, The join is unitary | part | `Coupling.join_probability`, `Qubits.two_swaps_find_nothing` | the probability 1/6, and that a product of two unitaries is one; not that uniform means unitary |
| Lemma S2.24, The commutant | part | `Coupling.commutant_dimension` | the dimension three at d = 2 and 3 |
| Theorem S2.25, The unique readout | whole | `Even.only_the_trace` | the unit and that no direction weighs more are hypotheses, as in the theorem |
| Lemma S2.28, What a found pair leaves open | part | `Apart.places_apart`, `Apart.no_more_than_levels`, `Apart.left_open` | (i), with real directions for its last clause, and the numbers of (iii); not the average of (ii) |
| Lemma S2.29, What the found pairs leave of a site | part | `Frames.found_site_bits`, `Frames.three_singlets`, `QM.outcomes_orthogonal_24` | (ii)'s chances and bits, and that two choices excluded exclude the third |
| Lemma S2.34, The measurable types | whole | `Coupling.selection_under_measurement_bound` | the measurement bound is a hypothesis |
| Lemma S11.2, Two docks | part | `Leptons.signs_balance`, `Leptons.rest_letter_iff`, `Leptons.rest_letter_traceless`, `Leptons.body_iff` | that a matrix beta exists just for an even number of docks, half of each sign, for every number; not the forms that carry it |
| Lemma S11.5, Equivalent representations at the two docks | part | `Apart.alike_at_rest` | that the two blocks are of one size and the two actions equivalent; that a matrix beta which commutes with the rotations acts on the blocks alone is reasoned |
| Lemma S3.6, What swaps keep | part | `Swap.degree_swap`, `Swap.length_swap`, `Swap.ends_swap`, `Swap.hubs_swap`, `Swap.darkness_never_falls`, `Swap.core_protected`, `Swap.networks_kept` | (i), (ii), (iv), (v), and (vi); not (iii) and (vii) |
| Lemma S2.11, Swaps find pairs | part | `Pairs.full`, `Pairs.complete`, `Pairs.chances_add_up`, `Pairs.cyclic_shifts`, `Pairs.two_places`, `Pairs.one_left_over` | (i) whole, for any two ends and any state, and (iii)'s parity; (ii) is reasoned |
| Lemma S4.1, The swap's outcomes | part | `QM.outcomes_orthogonal`, `QM.outcomes_complete`, `QM.outcomes_are_pairs` | at ranks 2 to 4, for the displacements |
| Theorem S4.6, Average over bases | part | `Coupling.commutant_dimension` | one case |
| Lemma S4.15, An unmeasured link | part | `Coupling.readout_dimension` | the 24 of an unmeasured arm and the 36 of a measured one, as used |
| Lemma S19.5, What a hub lets through | part | `Frames.passages`, `Lines.ends_add_up_4`, `Lines.ways_of_a_turn` | the ranks of (i) and (ii) and the ways of a turn in (iii) |
| Lemma S11.24, The order of two whole changes gives no handedness | part | `Neutrinos.eta_order`, `Passings.nine_shifts`, `Passings.open_shifts` | (i), (ii), and the bounds of (iii); not (iv) |
| Lemma S11.26, A turn at a full qutrit | whole | `Lines.ends_add_up`, `Lines.ends_overlap`, `Lines.one_way_step`, `Lines.mean_one_way`, `Steps.even_ends`, `Steps.exchange_turns`, `Steps.mirror_turns`, `Steps.no_two_ways`, `Passings.one_end_even`, `Passings.two_ends_alike` |  |
| Lemma S11.28, A turn moved on by one end | part | `Lines.ends_add_up` | (ii) |
| Lemma S11.32, A ring is one site | part | `Lines.ring_is_a_site`, `Lines.step_counts`, `Lines.nine_is_one_and_eight` | (i) whole, the counts of (ii) to (iv) |
| Lemma S6.16, A value that no pair holds is the same for all parts | part | `Apart.alike`, `Apart.two_parts` | (ii); (i) is reasoned |
| Lemma S6.3, When outcomes are independent | part | `Apart.apart` | (ii)'s product of the weights, before any power is taken; (i) and (iii) are reasoned |
| Lemma S6.9, Two ways that nothing weighs are equally likely | part | `Rules.no_bits_recorded`, `Rules.means` | that every rational chance but one half records bits; not that no other thing weighs the two |
| Lemma S6.11, What two swaps share | part | `Steps.share_nothing`, `Steps.cut_is_product`, `Qubits.one_copy`, `Frames.no_mixed_answer`, `Lines.out_eq`, `Lines.out_halves`, `Lines.along_bounds` | (i), (iii), (iv)'s chances, and (ii) at a (3,3) link; not the bits |
| Lemma S6.13, Nothing recorded is lost | whole | `Found.different`, `Found.stays_different`, `Found.no_other_outcome`, `Found.directions_left`, `Found.directions_of_a_mass` | a change whose outcome is kept enters as one that keeps all overlaps |
| Lemma S6.20, Uniqueness of the chain functional | part | `Shares.no_zero_falling`, `Shares.no_zero_rising`, `Shares.one_exponent`, `Even.unrecorded_frames` | the factor c(r): that it is nowhere zero, and that one exponent serves all parts; not Gleason's theorem |
| Lemma S6.23, Shares | part | `Shares.few_records` | (iii); not (i) and Hoeffding's bound in (ii) |
| Lemma S7.3, A position from its hops | part | `Spacetime.interval`, `Spacetime.sl2_keeps_interval`, `Spacetime.stays_hermitian` | (iii) |
| Lemma S10.3, The acting center | part | `Coupling.Q_on_link`, `Coupling.Q_central`, `Coupling.center_one_dimensional`, `Coupling.Q_is_six_i_Y`, `Measurements.letter_is_a_number`, `Measurements.letter_zero` | whole at (2,3); at other dimensions, the number d2 - d1 alone |
| Corollary S10.4, Charge quantization | whole | `Charge.quantization`, `Leaves.quantization` |  |
| Theorem S10.5, The stabilizer of the pair ket | whole | `Coupling.action_rank`, `Coupling.stab_independent`, `Coupling.stab_annihilates`, `Coupling.stab_center_one_dimensional` |  |
| Lemma S10.7, The conserved net number | part | `Charge.weights_line`, `Leptons.ward_uniform` | its core at the dimensions used |
| Theorem S10.8, The Ward identity and the dressing per unit | part | `Leptons.ward_uniform` | for the lepton networks, not for the 172 records |
| Lemma S11.15, The handedness protects the core | part | `Swap.core_protected_lepton` | (iv) on the lepton networks |
| Lemma S11.17, One core ring | part | `Steps.other_cores`, `Steps.rings_close`, `Steps.three_ways` | that on the two other networks the charge is not defined, on all of their orientations |
| Lemma S11.20, The pieces | part | `Leptons.hub_forced` | at a corner of the core; not the enumeration of the pieces |
| Lemma S11.38, Dimension four in bodies | part | `WhichParticles.hubs_have_four` | that every hub has four levels and what the others add, from the count of loops, at every size |
| Lemma S13.2, One doublet | whole | `Leptons.one_doublet` | the pieces up to intermediate qubits |
| Lemma S13.8, Leaves | part | `Leaves.quantization` | one clause |
| Lemma S13.6, The weak dock | part | `Leaves.t3_form`, `Leaves.agreement_one_string`, `Leaves.agreement_no_string`, `WhichParticles.forms_agree` | the one form of T3 among the 125, and where the two forms of Q agree, on every orientation; not where a record runs |
| Lemma S13.4, Balance | whole | `Balance.main` |  |
| Lemma S13.12, A flip is a swap with its W | part | `Lines.flip_is_swap`, `Lines.like_ends_qubit`, `Lines.like_ends_qutrit`, `Steps.flip_on_bras`, `QM.swap_2` | (i), (ii), (iii) for all 64 choices, and (v); (iv) follows from them |
| Proposition S13.23, What distillation forms | part | `Swap.degree_swap`, `Swap.qudits_swap` | what swaps keep; not which networks are reached |
| Lemma S13.31, Swaps and bodies | part | `Swap.degree_swap`, `Swap.hubs_swap`, `Swap.core_protected` | what swaps keep: every degree, the hubs where no ququart takes part, and the core; not that the four links of a swap have one rank, nor the flips |
| Lemma S13.32, One link of rank three | part | `WhichParticles.weights`, `WhichParticles.one_direction` | the weights at the site, and the one direction that is left; not that the turn of a ring changes nothing |
| Lemma S13.33, Bodies open at two docks alone | part | `WhichParticles.loops_two_docks`, `WhichParticles.even_qutrits`, `WhichParticles.forty_five`, `WhichParticles.thirty_six` | the counts at every size; not the shapes of the networks |
| Lemma S13.34, Bodies with a dark doublet | part | `WhichParticles.loops_from_slots`, `WhichParticles.corners_are_qutrits`, `WhichParticles.ways_of_bodies` | (ii)'s loops, qutrits, and ways, at every size; not the weak dock, nor how the parts hang |
| Lemma S14.2, Coupling at the ends | part | `Kept.only_closed_ways`, `Kept.only_uniform`, `Kept.at_the_free_slots`, `Kept.total_charge`, `Leptons.hub_passes_no_pair`, `Leptons.hub_forced`, `Leptons.lemma1_fills_the_core` | on every connected network, that phases act through closed ways alone and a change of basis through the free slots, and the bound kr; not the size of the flux through a closed way |
| Theorem S15.3, The configurations under the derived bounds | part | `Coupling.configuration_unique`, `Coupling.selection_under_measurement_bound` | which one is chosen; not the list of 76 |
| Lemma S15.4, Where two measurements of light meet | part | `Frames.passages`, `Frames.lined_up` | the ranks and the 24, and where the planes stand |
| Theorem S15.5, Uniqueness | whole | `Coupling.configuration_unique` | the measurement bound is a hypothesis |
| Lemma S15.7, The readout dimension | whole | `Coupling.readout_dimension` |  |
| Lemma S15.8, The unit of the readout and of the count | part | `Coupling.unit_of_the_count` | B(Q, Q) = 1; not the forms compared |
| Lemma S15.12, The count names no plane | part | `Lines.any_two_planes`, `Lines.only_these`, `Lines.weight_of_a_full_pair`, `Lines.three_full_links`, `Lines.other_names` | (i) and (ii), and that the interchange of (iii) is the plain one with other names; not the counts of open states |
| Corollary S15.14, The records | whole | `Coupling.product_count`, `Coupling.record_count`, `Coupling.records_orthogonal`, `Coupling.records_exchange_eigenbasis`, `Measurements.record_table` |  |
| Theorem S15.21, The further records | whole | `Coupling.commutators_single`, `Coupling.commutator_records`, `Measurements.product_spelling` |  |
| Lemma S15.25, The sizes of the eigenspaces | whole | `Coupling.sectors`, `Coupling.sector_polynomials` |  |
| Theorem S15.27, The weight rule | part | `Coupling.weight_factors`, `Coupling.exchanges_agree_with_pairings`, `Measurements.product_spelling` | the weights on every record and on the four eigenspaces; that the interchanges weigh so enters as a definition |
| Corollary S15.29, The weight as a product | whole | `Coupling.record_ways`, `Measurements.product_spelling` |  |
| Theorem S15.34, Value | whole | `Coupling.main`, `Values.alpha_inverse` |  |
| Lemma S15.40, A crossing counts its ways | part | `Coupling.main`, `Coupling.record_ways` | the number; not the crossings in time |
| Lemma S15.16, Two operators at one site | part | `Quarks.phases`, `Lines.order_end`, `Steps.order_end_qubit`, `Steps.two_letters_step` | (i), and the operator and the means of (ii) and (iii); not (iv) |
| Lemma S15.17, An order is the end at which a product stands | whole | `Lines.order_end`, `Lines.order_end_rest`, `Lines.one_way_step`, `Steps.order_end_qubit`, `Steps.exchange_turns` |  |
| Lemma S15.18, From one end of a site to another | part | `Passings.in_out`, `Passings.in_out_one_way`, `Lines.two_ends_4` | at a qutrit, and the ratio of (i) at a ququart |
| Lemma S15.19, Three operators at one site | whole | `Lines.three_letters`, `Lines.three_letters_order`, `Lines.three_letters_no_order`, `Lines.order_is_a_third`, `Lines.mean_no_turn`, `Lines.mean_one_way`, `Lines.three_letters_checked` |  |
| Lemma S15.67, Four ends to a node | part | `Nets.Tree.four_ends`, `Nets.Tree.counts` | which nodes have four free ends, over all networks without a loop; not that the vacuum asks for four |
| Lemma S15.68, Where a row ends | part | `Nets.Tree.counts`, `Nets.Tree.four_ends`, `Nets.Tree.same_outside`, `Steps.trade`, `Nets.even_nodes`, `Nets.inner_chain_left_out` | (i) whole, and the counts of (ii) and (iii); not that the two weigh alike |
| Lemma S15.71, What an open network leaves | part | `Steps.open_at_rest`, `Steps.never_open`, `Nets.open_move` | (i) and (ii) at rest, from the Lagrangian given; not (iii) |
| Lemma S15.72, A closed qubit turns under one group alone | whole | `Qubits.one_qubit_one_turn`, `Qubits.vector_commutant`, `Qubits.doublet_commutant` | the list of what a turn can be on three states is a hypothesis, from the books |
| Lemma S15.73, The one step that opens a closed qubit | part | `Qubits.steady_level`, `Qubits.steady_second_order`, `Qubits.same_letter_other_sign`, `Qubits.three_open_states`, `Qubits.dot_square` | (i)'s level, (iii)'s sizes, and (iv) |
| Lemma S15.74, What an exchange with an end of a W leaves | part | `Qubits.either_end`, `Qubits.exchange_is_sixteen`, `Qubits.open_three_quarters`, `QM.swap_2` | (i) whole, and (iii)'s quarter; not (ii) |
| Lemma S15.59, The number of directions at short lengths | part | `Nets.missing_polarizations`, `Nets.polarizations`, `Nets.two_polarizations`, `Steps.directions_from_slope` | the equation and the counts of loops; not the integrals |
| Lemma S15.61, The scheme at every order | part | `Steps.scheme_constants` | (i)'s first two orders |
| Lemma S17.2, The measurement of a body | part | `Leptons.first_powers`, `Leptons.dressing_by_passage`, `Leptons.dressing_by_count`, `Measurements.measurement_ranks`, `Measurements.products_needed`, `Measurements.label_not_recorded` | the counts on every filling, the ranks 4, 7, and 9 at one placement, and that one measurement fixes no label at any; not that a measurement brings one operator |
| Lemma S17.3, The count as a mass | whole | `Leptons.rest_mass`, `Leptons.rest_letter_as_mass_term` |  |
| Lemma S17.8, A turn counts its ways | part | `Steps.ways_add`, `Nets.turn_ways` | one side's count, a way's own phase, and (iii) |
| Lemma S17.6, The ends of a full site | part | `Lines.ends_add_up`, `Lines.ends_add_up_4`, `Lines.ends_overlap`, `Lines.two_ends_4`, `Steps.order_end_qubit`, `Steps.exchange_turns` | (i) at d = 2, 3, 4 |
| Theorem S17.13, The numbers of a body | part | `Leptons.commutant_scalar` | the charge's part |
| Lemma S17.18, The price of an off-diagonal entry | part | `Price.entry_unit`, `Price.pairings_diagonal`, `Price.step_gain`, `Nets.step_price`, `Nets.three_qubits_fixed` | the 4^3 conditions on the coupling's measured ends, 36^3 - 4^3, and 2915/2912; that an entry fixes the third qubit is reasoned |
| Lemma S17.24, What a count includes of a cloud | part | `Leptons.closure`, `Leptons.cut_placement`, `Measurements.ends_of_light` | which docks take light and where the clouds are cut; not why |
| Lemma S17.28, Bodies and light are found whole | part | `Found.light_alone`, `Found.nothing_beside_light` | (i); (iii) is an input |
| Lemma S17.29, What a count leaves out | part | `Found.light_can_be_fixed`, `Found.light_alone` | which carrier a measurement could fix, and that light alone could be found beside a body at rest |
| Corollary S17.26, Whole clouds | part | `Leptons.closure`, `Leptons.light_docks`, `Measurements.ends_of_light`, `Measurements.letter_zero` | for the electron, the muon, and the tau; not for every body |
| Lemma S17.22, Swaps inside and outside a count | whole | `Qubits.inside`, `Qubits.cut_kept`, `Qubits.outside`, `Qubits.across` |  |
| Lemma S17.33, Where a path ends | part | `Nets.only_an_exponential`, `Nets.share_of_a_wave`, `Nets.share_even` | (ii) at whole stretches and (iii)'s algebra; not (i) |
| Lemma S17.37, Which body ends a cloud | part | `Nets.largest_body`, `Measurements.long_wave`, `Measurements.neutral_whole`, `Measurements.ends_of_light` | that the largest body has every wave that any of them has, (ii)'s phase, and at which docks light has an end; not (iii) |
| Lemma S18.3, A cloud multiplies the mass | part | `Nets.only_an_exponential`, `Leptons.cloud_constants`, `Leptons.share_constants`, `Muon.muon_mass` | the exponential at whole stretches and the constants 3/2 and 3/8; not that light multiplies a mass |
| Lemma S18.9, Koide's ratio from counts | part | `Koide.from_counts`, `Koide.leading`, `Koide.even_core`, `Koide.no_whole_numbers`, `Koide.at_the_counts` | (i), with 4/b^3 for its rest, and (ii); not (iii), which rests on Baker's theorem |
| Lemma S20.2, Root of the mean | whole | `Means.root_of_the_mean`, `Means.cauchy` | complex states as real ones of twice the entries |
| Lemma S20.5, Planes that nothing records | whole | `Lines.planes_add_up`, `Lines.unrecorded_link`, `Lines.both_planes`, `Lines.both_planes_any_way`, `Lines.twirl_exchange` |  |
| Lemma S20.12, Outcomes at an off-diagonal entry | whole | `Rules.step_answers` |  |
| Lemma S20.13, Joint outcomes | whole | `Rules.finds_alike`, `Rules.finds_entry`, `Rules.finds_itself` |  |
| Lemma S20.7, Held outcomes | part | `Qubits.one_copy`, `Qubits.no_rank_one`, `Frames.no_mixed_answer` | that a two-valued answer is on one copy, at every d; that it keeps the pair of each copy is the hypothesis |
| Lemma S20.16, Label and color exclude each other | whole | `Lines.label_or_color`, `Lines.color_passes`, `Lines.colors_stay`, `Lines.letters_order`, `Lines.colors_leave` |  |
| Lemma S20.17, What two measurements record together | whole | `Lines.one_letter`, `Lines.two_ends_mean`, `Lines.one_question`, `Steps.one_letter_any` |  |
| Lemma S20.21, Phase of one swap on one record | whole | `Quarks.phases`, `Passings.one_swap_one_record` |  |
| Lemma S20.25, Three unbiased questions | whole | `Lines.three_questions`, `Lines.two_questions`, `Lines.three_questions_kept`, `Lines.two_orders_one`, `Lines.two_ends_mean` |  |
| Lemma S20.34, A mass without a scheme | part | `Steps.scheme_takes_all`, `Steps.scheme_first`, `Steps.start_kept`, `Nets.four_ninths` | (i) on series and (ii) order by order; not (iii) |
| Lemma S20.35, The mass at a sure swap | part | `Nets.sure_swap`, `Nets.mass_length` | (i) and (iii)'s length; the rest is analysis |
| Lemma S22.9, One photon at a slot | part | `Measurements.three_slots` | (ii)'s chances; not the maps of (i) |
| Lemma S26.16, What shuts a measurement out | part | `Measurements.one_end_free`, `Measurements.three_slots` | the chances of (i) and (iv); what shuts a measurement out is reasoned |
| Lemma S26.18, Light from dock to dock | part | `Measurements.once_each`, `Measurements.dock_states`, `Gravity.exponent`, `Gravity.newton`, `Inputs.Result.newton_by_light` | (ii)'s 35 states, once each, and (v)'s number; the steps between stand by name in Part R |
| Lemma S27.9, Every cut of a network is uniform | part | `Even.side_of_a_cut`, `Even.outcome_on_a_cut`, `Even.unrecorded_frames`, `Even.no_more_directions` | (i)'s uniform side, (ii), (iii)'s swap whose bases nothing records, and (iv); not that every allowed change keeps full pairs |
| Lemma S27.10, Count and chance | part | `Nets.count_and_chance` | (ii) for a state that is mixed over sigma's ways |
| Lemma S27.24, The area law and the strength of gravity | part | `Gravity.pure_number`, `Inputs.Result.newton_by_light` | (iii)'s number and the equation with its steps named |
| Lemma S27.4, One swap and one pair to a hop | part | `Nets.one_corner`, `Nets.one_link_to_a_cube`, `Nets.links_by_volume`, `Nets.once`, `Nets.once_converse`, `Nets.swaps_to_bits`, `Nets.firstChances_eq` | (iv)'s cube in any dimension and (iii)'s algebra; not (i) and (ii) |
| Lemma S27.6, The value of a number that nothing gives | part | `Rules.least_or_sure` | the last step of (i) |
| Lemma S27.7, Only a sure measurement fixes a thing | whole | `Rules.only_a_sure_measurement`, `Rules.sixteen_answers` |  |
| Lemma S27.33, The sign of the cosmological constant | part | `Found.areas`, `Found.edge`, `Rules.least_or_sure` | (i)'s areas and (ii)'s last step; not (iii) |
| Lemma S27.48, One geometry while an outcome can be undone | part | `Shares.History.seldom_undone`, `Shares.many_histories` | (iii), on every finite history; not (i), (ii), and (iv) |
| Lemma S30.20, Pairs of like ways | part | `Bounds.all_pairs_count`, `Bounds.like_pairs_count` | (i) and (ii); not (iii) |
| Lemma S30.23, One crossing, one passage | part | `Found.as_a_logarithm`, `Found.to_the_crossing` | that passages which go by the ratio alone add as a logarithm, and the two parts of the way to the final horizon; not one passage to a crossing |
| Lemma S30.26, Light that is recorded once | part | `Found.recorded_once`, `Found.each_part_alike`, `Found.all_the_outcomes`, `Found.not_a_each_time`, `Found.one_state_of_waves`, `Found.as_a_logarithm` | (i), (ii)'s sum of amplitudes, and (iii)'s passages; not (iii)'s waves |
| Lemma S34.11, Chances independent of the state | whole | `Qubits.finds_nothing`, `Qubits.two_swaps_find_nothing` |  |
| Proposition 31, Crossing | part | `QM.swap_2`, `QM.swap_3`, `QM.swap_4` | one swap at equal ranks |
| Lemma S32.7, Three full links at a qutrit | part | `Frames.passed`, `Frames.lined_up` | the trace, and the algebra over any ordered field; the determinant enters as given |
| Lemma S33.4, The plateau in counts | whole | `Rules.share_out`, `Rules.share_out_needs_exchange` |  |
| Lemma S39.4, One path, two lengths | part | `Gravity.two_lengths`, `Gravity.horizon_by_the_electron` | (i), and the exponent of (ii); not (iii) |
| Lemma S41.5, The parts of a swap | part | `Passings.order_of_labels` | the numbers of (iii) |
| Lemma S41.7, All operators count, or none | whole | `Rules.rule_form`, `Rules.all_or_none`, `Rules.both_rules`, `Rules.other_end`, `Rules.directions_and_orders`, `Witness.all_or_none_here`, `Frames.corner_all_or_none` |  |
| Lemma S41.20, A bounded region has finitely many qudits | part | `Bounds.chains_bounded` | (i)'s bound on the rows; not (ii) |
| Lemma S26.11, Shared ends | part | `Bounds.no_first_shared_end`, `Bounds.swap_needs_shared_end` | (i) and (ii) for pairs by themselves; not with bodies among them; (iii) follows |
| Lemma S22.4, One insertion in a nucleon | part | `Bounds.odd_insertions` | that an amplitude in which one doublet is joined takes an odd number of inserted ends, so none without an insertion; not the least operators of (i), which a script counts, nor (iii) |
| Lemma S11.30, A uniform and pure turn goes one way | part | `Steps.even_ends`, `Lines.one_way_step`, `Lines.ring_is_a_site` | that a state uniform at the ends and pure goes one way, and that a ring is one site |

The rest, with what Lean has near them:

- Proposition 1, Measurement bound: Lean has another road to the line d1 d2 <= 6 (Coupling.readers_reproduce_the_bound); the paper's own road is not in Lean.
- Proposition 6, Size: Part R names it as a step (Inputs.Step.unitOfArea).
- Proposition 9, Ends: Lean has the parity of intermediate qubits on a line (QM.relay_parity), which is near by.
- Theorem 21, Which particles exist: Lean has the counts behind the four lemmas on which its proof rests (WhichParticles).
- Proposition 23, Level: Part R names it as a step (Inputs.Step.strand).
- Proposition 27, Conjugates: Lean has a step behind it: on the walk, a body with a mass and without its conjugate has no light cone, and the whole walk has one (Mirrors.bodies_alone, two_energies, cone).
- Proposition 28, Area law: Part R names it as a step (Inputs.Step.areaLaw) and draws G = a/4 ln 2 from it (Inputs.Result.newton).
- Corollary S2.6, A single copy: Lean has that swaps keep it (Swap.simple_swap).
- Theorem S4.12, Where records lie: Lean has where the lepton clouds are cut (Leptons.cut_placement), not why.
- Lemma S12.3, The sign from a pair of like ends: Lean has the order's sign at a qubit (Leptons.order_sign), which is near by.
- Lemma S19.9, Shared count: Part R names it as a step (Inputs.Step.sharedCount).
- Lemma S20.28, One sense for every turn: Lean has the turn that one step gives on the singlet ring of three qutrits and on the octet ring (Lines.one_way_ring).
- Lemma S22.11, Ways lost to events at a junction: Lean has the color that measurements leave at a junction (Quarks.junction_marginal), which is near by.
- Lemma S34.9, What the end of inflation records: Part R names it as a step (Inputs.Step.eachPlacement).
- Lemma S33.7, The plateau's zero: Part R draws the number 4 pi 12^8 from its steps by name (Inputs.Result.zero_of_the_plateau).
- Lemma S33.17, Why inflation ends: Part R names it as a step (Inputs.Step.endsAtZero).
- Lemma S33.18, Where inflation ended: Part R names it as a step (Inputs.Step.endsAtZero).
- Lemma S33.19, The heat takes the least time: Part R names what it leaves as a step (Inputs.Step.allHeat).
- Lemma S34.16, Twelve units in each horizon: Lean has the sum behind the twelve units alone (Nets.twelve_units).
- Lemma S34.4, No carrier meets the relic: Lean has the ranks alone (Steps.no_way_in_ranks).

No theorem belongs to: Proposition 5, Sprinkling; Proposition 8, Unmeasured swaps; Proposition 18, One sign; Proposition 22, Ticks; Corollary S2.15, Weights of placements; Corollary S2.2, A qudit; Lemma S2.36, What measurements carry; Lemma S2.10, Every bit is held by a pair; Lemma S6.5, One pair at a time in a slot; Lemma S6.7, What swaps find at the ends of a thing; Lemma S6.19, Gleason's theorem for swaps; Lemma S6.21, States and outcomes; Lemma S6.28, Unmeasured changes; Lemma S5.4, The second law as an equality; Lemma S5.6, Forgotten and recorded again; Lemma S5.7, The second law between any two times; Lemma S9.22, Correlations at a distance from near pairs; Lemma S11.46, Two measurements distinguish three kinds of bodies; Proposition S13.27, Sterile networks; Corollary S14.6, Ququart pairs; Lemma S15.23, Where an order shows; Lemma S15.26, The ways of a record; Lemma S22.7, What one end gives, the other takes back; Lemma S27.22, The same rate for all matter; Lemma S27.11, All cuts uniform at once; Lemma S27.13, What makes a boundary; Lemma S27.44, A history is one linear map; Lemma S27.46, The cone of a record; Lemma S30.17, A way and a pair; Lemma S30.18, The count of an uninterrupted measurement; Lemma S30.25, Equal chances along the path; Lemma S32.11, What the first network contained; Lemma S30.6, Nothing marks a horizon; Lemma S30.7, What is recorded outside stays recorded; Lemma S30.8, A horizon of any age; Lemma S30.9, A black hole holds finitely many records; Lemma S32.13, Every first network condenses; Lemma S32.16, No frame comes back turned; Lemma S33.23, Inflation is over at the first zero; Lemma S33.14, Where the ticks have waves; Lemma S40.7, A last thing recorded; Lemma S26.12, The qudits of the vacuum; Lemma S7.13, Only records have positions; Lemma S15.64, A full site and a field; Lemma S16.12, The top's string is open; Lemma S33.25, Why the perturbations are adiabatic; Lemma S17.35, The pole of a record; Lemma S41.22, Names.

<!-- end of statements -->

## Generated files

| file | written by | from |
|---|---|---|
| `ChainTheory/LedgerRows.lean` | `make_ledger.py FIGURES` | the files of the paper's `figures/` from which its input tables are printed |
| `module_map.tsv`, `ChainTheory/Report.lean` | `make_lists.py` | the modules |
| `axioms_report.txt` | `build.sh` | `Report.lean`, by Lean |
| the rows of the table "What each result of Part R needs" | `needs_table.py` | `Needs.lean`, by Lean |
| the table of statements above | `statements.py` | `statements.tsv` |

If a price of the input tables changes, run `make_ledger.py` and build again. Where a total then differs from a theorem of `Ledger`,
Lean refuses it. `make_ledger.py`, `make_lists.py`, and `statements.py` compare and write nothing with `--check`.

## The audit and the mutation tests

`audit.py` checks that there is no `sorry`, no axiom declaration, and no native or unsafe code outside comments; that the numbers which
the paper calls outputs occur in theorems alone and never in a definition; that every module is listed, imported once by the top module,
and headed by two lines; that the generated lists agree with the sources; and that the axiom report covers every theorem and names no
axiom but Lean's three standard ones, `propext`, `Classical.choice`, and `Quot.sound`.

The mutation tests change one definition, sign, or clause at a time, and Lean must refuse what follows from it. The one exception
is `wX_dA_equiv` of Part A, an equal way to write a definition, which must pass. A value in an interval is known to the interval's width
alone, so a smaller change, such as one in the last digit of the speed of light, would pass too.

```
export LEAN="$(lake env which lean)"
python3 mutations_coupling.py [case ...]     Part A
python3 mutations_leptons.py [case ...]      Part B
python3 mutations_parts.py [case ...]        Parts F to N and Q
python3 mutations_lemmas.py [word ...]       Parts K, O, R, S, T, and U; needs the library built
python3 mutations_statements.py [word ...]   Part S, its modules on statements of the paper itself and those with them; needs the library built
```
