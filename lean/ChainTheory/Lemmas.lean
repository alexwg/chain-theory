import ChainTheory.Questions
import ChainTheory.Passings
import ChainTheory.Witness
import ChainTheory.Price
import ChainTheory.Pairs
import ChainTheory.Measurements
import ChainTheory.Census
import ChainTheory.WhichParticles
import ChainTheory.Bounds
import ChainTheory.Means
import ChainTheory.Insertions
import ChainTheory.Mirrors
import ChainTheory.Rings
import ChainTheory.Planes
import ChainTheory.Even
import ChainTheory.Found
import ChainTheory.Apart
import ChainTheory.Shares
import ChainTheory.Koide
import ChainTheory.QubitRecords

/- ChainTheory.Lemmas: Part S, its main theorem.
   Joins the modules of Part S, the finite lemmas of the Supplement and statements of the paper. -/

set_option autoImplicit false

namespace ChainTheory

/-!
Part S checks lemmas of the Supplement, and statements of the paper, that are finite or pure algebra. Its modules: Lines, Sites,
Letters, and Questions (operators on the closed lines of a full site); Rules and Weights (what a rule, a find, a weight, or an
unrecorded number can be); Pairs (the full pairs of two ends); Nets (where a row ends, once to a hop, prices); Qubits (the closed qubit, the
two ends of a W, swaps inside and outside, held outcomes); Frames, Steps, and Passings (what changes of basis keep, open networks, what the
ends of a site show); Measurements (the measurement of a body, the docks of light, what shuts a measurement out); Census, WhichParticles,
and Bounds (how a count splits, which networks are particles, a bounded region, shared ends); Means (the root of the mean); Price (an
entry's unit on the coupling's measured ends); Records (the one map by which predictions are made, with QubitRecords for its hypotheses);
Motion (a swap of two pairs in motion); Kept (what is kept where nothing records a turn, and what a slow mode meets); Insertions (how many
ends of the vacuum a mass takes); Mirrors (a body that walks alone); Rings and Planes (one way round three qutrits, any two planes of one);
Even (the pair ket, the readout, a uniform cut); Found (what a record fixes, light beside a body and on its way); Apart and Shares (places
that a swap could tell apart, parts that share nothing, chances as shares, what can still be undone); Koide (Koide's ratio); and Witness
(numbers for which the hypotheses of `all_or_none` hold). Most are identities over any commutative ring, or over any field, the complex
numbers among them, with an adjoint entered as a second matrix. Each doc line names the lemma and its clause, and what is left out. A step
that the paper reasons and does not prove stands in no statement here, or it is a hypothesis with its own name.
-/

namespace Lemmas

/-- Part S together, one theorem or two for each lemma of the Supplement that Lean checks whole, and those of its clauses, and
for the statements of the paper that it takes up. -/
theorem main :
    -- three operators at one site, two swaps, planes, one operator, a label or a color
    type_of% @Lines.three_letters_order ∧ type_of% @Lines.three_letters_no_order ∧ type_of% @Lines.mean_no_turn ∧
    type_of% @Lines.mean_one_way ∧ type_of% @Steps.share_nothing ∧ type_of% @Lines.along_bounds ∧ type_of% @Lines.planes_add_up ∧
    type_of% @Lines.both_planes_any_way ∧ type_of% @Lines.one_letter ∧ type_of% Lines.one_question ∧ type_of%
    @Lines.label_or_color ∧
    type_of% Lines.colors_stay ∧
    -- all or none, one pair more, only a sure measurement, finds, outcomes at an off-diagonal entry, the plateau in counts
    type_of% @Rules.all_or_none ∧ type_of% Rules.no_bits_recorded ∧ type_of% Rules.only_a_sure_measurement ∧ type_of% @Rules.finds_entry ∧
    type_of% @Rules.finds_itself ∧ type_of% @Rules.step_answers ∧ type_of% @Rules.share_out ∧
    -- one qubit, one turn; inside and outside; a swap that finds nothing; a held outcome; either end of a W
    type_of% @Qubits.one_qubit_one_turn ∧ type_of% @Qubits.inside ∧ type_of% @Qubits.outside ∧ type_of% @Qubits.finds_nothing ∧
    type_of% @Qubits.one_copy ∧ type_of% Qubits.either_end ∧
    -- where a row ends, once to a hop, the price of an off-diagonal entry, an open network, a line-up, two operators, three questions
    type_of% Nets.Tree.four_ends ∧ type_of% Nets.one_link_to_a_cube ∧ type_of% Nets.step_price ∧ type_of% @Steps.open_at_rest ∧
    type_of% @Passings.passings ∧ type_of% @Passings.in_out_one_way ∧ type_of% @Passings.one_swap_one_record ∧
    type_of% Price.entry_unit ∧ type_of% Steps.other_cores ∧ type_of% @Steps.cut_is_product ∧
    type_of% @Frames.lined_up ∧ type_of% @Lines.order_end ∧ type_of% Steps.two_letters_step ∧ type_of% Lines.three_questions ∧
    -- swaps find pairs, the measurement of a body, whole clouds, which body ends a cloud, what shuts a measurement out, light from dock to dock
    type_of% @Pairs.complete ∧ type_of% @Pairs.chances_add_up ∧ type_of% Measurements.measurement_ranks ∧ type_of% @Measurements.label_not_recorded ∧
    type_of% Measurements.ends_of_light ∧ type_of% @Measurements.neutral_whole ∧ type_of% @Measurements.one_end_free ∧ type_of% Measurements.once_each ∧
    -- how a count splits, which networks are particles, a bounded region, shared ends, like ways
    type_of% Census.measure_splits ∧ type_of% @WhichParticles.one_direction ∧ type_of% @WhichParticles.forty_five ∧
    type_of% @WhichParticles.thirty_six ∧ type_of% @WhichParticles.corners_are_qutrits ∧ type_of% WhichParticles.ways_of_bodies ∧
    type_of% @WhichParticles.hubs_have_four ∧ type_of% @Bounds.chains_bounded ∧ type_of% Bounds.no_first_shared_end ∧
    type_of% @Bounds.all_pairs_count ∧ type_of% @Means.root_of_the_mean ∧
    -- of the paper: records, motion through a swap, conservation, coupling at the ends, one measurement, every mass, conjugates
    type_of% @Records.only_one ∧ type_of% @Records.the_average ∧ type_of% @Records.tower ∧ type_of% @Motion.einstein ∧
    type_of% @Motion.chance_concurrence ∧ type_of% @Motion.at_a_link ∧ type_of% @Kept.unrecorded_turn ∧ type_of% @Kept.recorded_range ∧
    type_of% @Kept.behind_a_surface ∧ type_of% @Kept.only_closed_ways ∧ type_of% @Kept.at_the_free_slots ∧ type_of% @Kept.ticks ∧
    type_of% @Kept.one_mass ∧ type_of% @Insertions.complete ∧ type_of% @Insertions.fewest ∧ type_of% @Insertions.only_majorana ∧
    type_of% @Insertions.no_dirac ∧ type_of% Insertions.insertions ∧ type_of% @Insertions.boson_masses ∧ type_of% @Mirrors.cone ∧
    type_of% @Mirrors.bodies_alone ∧
    -- the pair ket, the readout, a uniform cut, nothing lost, light beside a body and on its way, any two planes, a ring that goes one way, Koide's ratio
    type_of% @Even.only_the_pair_ket ∧ type_of% @Even.only_the_trace ∧ type_of% @Even.outcome_on_a_cut ∧
    type_of% @Even.unrecorded_frames ∧ type_of% @Found.stays_different ∧ type_of% @Found.light_alone ∧
    type_of% @Found.nothing_beside_light ∧ type_of% @Found.areas ∧ type_of% @Found.recorded_once ∧ type_of% @Found.as_a_logarithm ∧
    type_of% @Lines.any_two_planes ∧ type_of% @Lines.other_names ∧ type_of% @Lines.one_way_ring ∧ type_of% Koide.no_whole_numbers ∧
    type_of% @Koide.from_counts ∧
    -- places apart, two docks alike, parts that share nothing, parts alike, one number, shares, what can still be undone
    type_of% @Apart.places_apart ∧ type_of% @Apart.no_more_than_levels ∧ type_of% @Apart.alike_at_rest ∧ type_of% @Apart.apart ∧
    type_of% @Apart.alike ∧ type_of% @Shares.no_zero_falling ∧ type_of% @Shares.few_records ∧ type_of% @Shares.History.seldom_undone :=
  ⟨@Lines.three_letters_order, @Lines.three_letters_no_order, @Lines.mean_no_turn, @Lines.mean_one_way, @Steps.share_nothing,
    @Lines.along_bounds, @Lines.planes_add_up, @Lines.both_planes_any_way, @Lines.one_letter, Lines.one_question,
    @Lines.label_or_color,
    Lines.colors_stay, @Rules.all_or_none, Rules.no_bits_recorded, Rules.only_a_sure_measurement, @Rules.finds_entry, @Rules.finds_itself,
    @Rules.step_answers, @Rules.share_out, @Qubits.one_qubit_one_turn, @Qubits.inside, @Qubits.outside, @Qubits.finds_nothing,
    @Qubits.one_copy, Qubits.either_end, Nets.Tree.four_ends, Nets.one_link_to_a_cube, Nets.step_price, @Steps.open_at_rest,
    @Passings.passings, @Passings.in_out_one_way, @Passings.one_swap_one_record, Price.entry_unit, Steps.other_cores,
    @Steps.cut_is_product, @Frames.lined_up, @Lines.order_end, Steps.two_letters_step, Lines.three_questions, @Pairs.complete,
    @Pairs.chances_add_up, Measurements.measurement_ranks, @Measurements.label_not_recorded,
    Measurements.ends_of_light, @Measurements.neutral_whole, @Measurements.one_end_free, Measurements.once_each,
    Census.measure_splits, @WhichParticles.one_direction, @WhichParticles.forty_five, @WhichParticles.thirty_six, @WhichParticles.corners_are_qutrits, WhichParticles.ways_of_bodies,
    @WhichParticles.hubs_have_four, @Bounds.chains_bounded,
    Bounds.no_first_shared_end, @Bounds.all_pairs_count, @Means.root_of_the_mean,
    @Records.only_one, @Records.the_average, @Records.tower, @Motion.einstein, @Motion.chance_concurrence, @Motion.at_a_link,
    @Kept.unrecorded_turn, @Kept.recorded_range, @Kept.behind_a_surface, @Kept.only_closed_ways, @Kept.at_the_free_slots, @Kept.ticks, @Kept.one_mass,
    @Insertions.complete, @Insertions.fewest, @Insertions.only_majorana, @Insertions.no_dirac, Insertions.insertions,
    @Insertions.boson_masses, @Mirrors.cone, @Mirrors.bodies_alone, @Even.only_the_pair_ket, @Even.only_the_trace,
    @Even.outcome_on_a_cut, @Even.unrecorded_frames, @Found.stays_different, @Found.light_alone, @Found.nothing_beside_light,
    @Found.areas, @Found.recorded_once, @Found.as_a_logarithm, @Lines.any_two_planes, @Lines.other_names, @Lines.one_way_ring,
    Koide.no_whole_numbers, @Koide.from_counts, @Apart.places_apart, @Apart.no_more_than_levels, @Apart.alike_at_rest, @Apart.apart,
    @Apart.alike, @Shares.no_zero_falling, @Shares.few_records, @Shares.History.seldom_undone⟩

end Lemmas

end ChainTheory
