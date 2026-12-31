import ChainTheory.Coupling
import ChainTheory.Leptons

/- ChainTheory.Measurements: Part S, what measurements find of a hub's label, of light, and of each other.
   Checks Sec. S17 (Mass, among others Corollary "Whole clouds"), Sec. S22 (Hadrons), and Sec. S26 (Vacuum). -/

set_option autoImplicit false

namespace ChainTheory
namespace Measurements

/-! ## The measurement of a body: which operators two measurements bring to a hub's (3,4) link -/

/-!
The (3,4) link of a hub has three directions, and so nine independent Hermitian operators. A measurement reaches it on a plane, one
plane for each way that it comes, and brings the operators of that plane, the identity among them: four. Two measurements fix,
besides their own operators, the products of an operator of the one with an operator of the other. How many of the nine this gives
is a rank. It is computed here for one placement of the planes in whole numbers (Gaussian integers); minors are polynomials in the
placement, so a rank reached once is reached in general position, for all placements but a set of weight zero. That a measurement
brings one operator and that the products are known as well are the paper's (Lemma "The measurement of a body").
-/

abbrev Vec := List GI
def g (a b : Int) : GI := ⟨a, b⟩
/-- The operator |a><b| on three directions. -/
def ketbra (a b : Vec) : Mat GI := a.map fun x => b.map fun y => GI.mul x (GI.conj y)
def addM (A B : Mat GI) : Mat GI := List.zipWith (List.zipWith GI.add) A B
def mulI (A : Mat GI) : Mat GI := A.map (·.map (GI.mul GI.I))
def negM (A : Mat GI) : Mat GI := A.map (·.map GI.neg)
def mulM (A B : Mat GI) : Mat GI :=
  A.map fun row => (List.range 3).map fun j =>
    (List.range 3).foldl (fun s k => GI.add s (GI.mul (row.getD k GI.zero) ((B.getD k []).getD j GI.zero))) GI.zero
/-- The four Hermitian operators on the plane of a and b. -/
def letters (p : Vec × Vec) : List (Mat GI) :=
  [ketbra p.1 p.1, ketbra p.2 p.2, addM (ketbra p.1 p.2) (ketbra p.2 p.1),
    mulI (addM (ketbra p.1 p.2) (negM (ketbra p.2 p.1)))]
/-- The even part of a product, twice: A B + B A. -/
def even (A B : Mat GI) : Mat GI := addM (mulM A B) (mulM B A)
/-- What two measurements fix together: the operators of each and the even parts of the products between them. -/
def together (A B : List (Mat GI)) : List (Mat GI) := A ++ B ++ A.flatMap fun x => B.map fun y => even x y
/-- A Hermitian operator on three directions as nine whole numbers. -/
def coords (A : Mat GI) : List Int :=
  let e (i j : Nat) : GI := (A.getD i []).getD j GI.zero
  [(e 0 0).re, (e 1 1).re, (e 2 2).re, (e 0 1).re, (e 0 1).im, (e 0 2).re, (e 0 2).im, (e 1 2).re, (e 1 2).im]
def brings (ops : List (Mat GI)) : Nat := rank (ops.map coords)

/-- One placement: the two ways of the first measurement, and the two of the second. -/
def way1 : Vec × Vec := ([g 1 0, g 0 0, g 0 0], [g 0 0, g 1 0, g 0 0])
def way1' : Vec × Vec := ([g 1 0, g 0 1, g 1 0], [g 0 0, g 1 0, g 1 1])
def way2 : Vec × Vec := ([g 1 0, g 0 0, g 1 1], [g 0 1, g 1 0, g 0 0])
def way2' : Vec × Vec := ([g 1 1, g 1 0, g 0 0], [g 1 0, g 0 0, g 0 (-1)])
/-- A direction of the label in general position, as an operator. -/
def label : Mat GI := let c : Vec := [g 1 0, g 1 1, g 2 (-1)]; ketbra c c

/-- LEMMA "The measurement of a body", the ranks: one measurement brings four of the nine operators by one way and seven by the
two ways round the core, and the label's direction is not among their sums; two measurements bring all nine, also if each comes by
one way alone. -/
theorem measurement_ranks :
    brings (letters way1) = 4 ∧ brings (letters way1 ++ letters way1') = 7 ∧
    brings (label :: letters way1) = 5 ∧ brings (label :: (letters way1 ++ letters way1')) = 8 ∧
    brings (together (letters way1) (letters way2)) = 9 ∧
    brings (together (letters way1 ++ letters way1') (letters way2 ++ letters way2')) = 9 := by decide +kernel

/-- Without the products the two measurements would bring seven of the nine by one way each, and leave the label open. -/
theorem products_needed : brings (letters way1 ++ letters way2) = 7 ∧ brings (label :: (letters way1 ++ letters way2)) = 8 := by
  decide +kernel

section
open Lean.Grind
variable {K : Type} [CommRing K]

/-- One measurement never fixes a label, at any placement of its two planes: let the first plane be the directions x with p x = 0
and the second those with q x = 0 (`qb` the conjugate of q). An operator A on the first gives nothing against p, and an operator B
on the second nothing against q. If the label's c c* (`cb` the conjugate of c) is a sum of two such operators, c lies in one of
the two planes (`dom`: a product is zero only if a factor is). -/
theorem label_not_recorded (dom : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0) (p qb c cb : Fin 3 → K) (A B : Fin 3 → Fin 3 → K)
    (hA : ∀ j, p 0 * A 0 j + p 1 * A 1 j + p 2 * A 2 j = 0) (hB : ∀ i, B i 0 * qb 0 + B i 1 * qb 1 + B i 2 * qb 2 = 0)
    (h : ∀ i j, c i * cb j = A i j + B i j) :
    p 0 * c 0 + p 1 * c 1 + p 2 * c 2 = 0 ∨ cb 0 * qb 0 + cb 1 * qb 1 + cb 2 * qb 2 = 0 := by
  apply dom
  have e : (p 0 * c 0 + p 1 * c 1 + p 2 * c 2) * (cb 0 * qb 0 + cb 1 * qb 1 + cb 2 * qb 2) =
      (p 0 * A 0 0 + p 1 * A 1 0 + p 2 * A 2 0) * qb 0 + (p 0 * A 0 1 + p 1 * A 1 1 + p 2 * A 2 1) * qb 1 +
      (p 0 * A 0 2 + p 1 * A 1 2 + p 2 * A 2 2) * qb 2 + p 0 * (B 0 0 * qb 0 + B 0 1 * qb 1 + B 0 2 * qb 2) +
      p 1 * (B 1 0 * qb 0 + B 1 1 * qb 1 + B 1 2 * qb 2) + p 2 * (B 2 0 * qb 0 + B 2 1 * qb 1 + B 2 2 * qb 2) := by
    have h00 := h 0 0; have h01 := h 0 1; have h02 := h 0 2
    have h10 := h 1 0; have h11 := h 1 1; have h12 := h 1 2
    have h20 := h 2 0; have h21 := h 2 1; have h22 := h 2 2
    grind
  rw [e, hA, hA, hA, hB, hB, hB]; grind
end

/-! ## The records of the coupling, end by end -/

/-- COROLLARY "The records", its counts: the six pairs of measured ends give 24, 24, 64, 24, 24, and 9 products; 73 have both observables at
ends of one kind and 96 one at each kind; the interchange of the two measurements keeps 11 and pairs the other 158, for 79 even and 79 odd
records. -/
theorem record_table :
    let ps := Coupling.products 3 2
    let at' (s t : Nat) := (ps.filter fun a => Coupling.letterSlots a == [s, t]).length
    [at' 0 1, at' 0 3, at' 0 2, at' 1 2, at' 2 3, at' 1 3] = [24, 24, 64, 24, 24, 9] ∧
    (ps.filter fun a => match Coupling.letterSlots a with | [s, t] => s % 2 == t % 2 | _ => false).length = 73 ∧
    (ps.filter fun a => match Coupling.letterSlots a with | [s, t] => s % 2 != t % 2 | _ => false).length = 96 ∧
    (ps.filter fun a => Coupling.exchAssign a == a).length = 11 ∧
    (ps.filter fun a => decide (Coupling.key a < Coupling.key (Coupling.exchAssign a))).length = 79 ∧ 11 + 2 * 79 = 169 := by
  decide +kernel

/-- COROLLARY "The product spelling": k = (2 - X)(3 - Y)/2 at every record, with X and Y its signs under the two interchanges, and the
values 1, 2, 3, and 6 come 79, 48, 42, and 3 times. Both interchanges return each of the three commutator records (Theorem "The further
records"). -/
theorem product_spelling :
    let k := fun r => Coupling.kOf 3 Coupling.objectWorld Coupling.objectTwoPoint r
    let rs := Coupling.recs 3 2
    rs.all (fun r => 2 * (k r : Int) == (2 - Coupling.sigX r) * (3 - Coupling.sigY Coupling.objectTwoPoint r)) = true ∧
    [1, 2, 3, 6].map (fun v => (rs.filter fun r => k r == v).length) = [79, 48, 42, 3] ∧
    (Coupling.commutatorRecs 3 2).all (fun r => Coupling.sigX r == -1 && Coupling.sigY Coupling.objectTwoPoint r == -1) = true := by
  decide +kernel

/-! ## Whole clouds: which docks have an end of light -/

/-- What the charge does to a link of dimensions d1 and d2 is to multiply it by i (d2 - d1) (Lemma "The acting center"): here without i. -/
def lightLetter (d1 d2 : Nat) : Int := (d2 : Int) - d1
/-- On the link as a whole the operator that is d2 on the one end and -d1 on the other is this number, on every state. -/
theorem letter_is_a_number (d1 d2 : Nat) (psi : Int) : (d2 : Int) * psi + -(d1 : Int) * psi = lightLetter d1 d2 * psi := by
  rw [← Int.add_mul]; rfl
/-- It is zero just where the two ends are alike, so on a tick, and not on the link of a qutrit with a qubit. -/
theorem letter_zero (d1 d2 : Nat) : lightLetter d1 d2 = 0 ↔ d1 = d2 := by unfold lightLetter; omega

/-- The docks at which a body is measured whose link takes light. -/
def endsOfLight (w : Leptons.Network) : List Nat :=
  w.measuredDocks.filter fun i => let l := w.link (w.dockLink i); lightLetter (w.dim l.1) (w.dim l.2) != 0

/-- COROLLARY "Whole clouds", its docks: the measurements find both ends of light on the electron, one on the muon, and none on the tau.
They are the docks that Part B calls light, and the count includes the whole cloud on the electron alone (`Leptons.closure`). -/
theorem ends_of_light :
    endsOfLight Leptons.networkE = [7, 8] ∧ endsOfLight Leptons.networkM = [12] ∧ endsOfLight Leptons.networkT = [] ∧
    [Leptons.networkE, Leptons.networkM, Leptons.networkT].all (fun w => endsOfLight w == w.lightDocks) = true := by decide +kernel

/-! ## Which body ends a cloud -/

section
open Lean.Grind
variable {K : Type} [CommRing K]

/-- LEMMA "Which body ends a cloud" (ii): a wave longer than a whole meets all of its ends alike, a ket end with the phase z and a bra end
with its undoing zb. All it does is to turn the whole by z once for each ket end that is not matched by a bra end. -/
def longWave (z zb : K) (ends : List Bool) : K := ends.foldr (fun ket s => (if ket then z else zb) * s) 1
theorem long_wave (z zb : K) (h : z * zb = 1) : ∀ ends : List Bool,
    longWave z zb ends * zb ^ ends.count true = zb ^ ends.count false := by
  intro ends
  induction ends with
  | nil => simp only [longWave, List.foldr_nil, List.count_nil]; grind
  | cons a l ih =>
    cases a
    · simp only [longWave, List.foldr_cons, List.count_cons] at ih ⊢
      simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, show (false == true) = false from rfl, Nat.add_zero]
      rw [Semiring.pow_succ, ← ih]; grind
    · simp only [longWave, List.foldr_cons, List.count_cons] at ih ⊢
      simp only [ite_true, beq_self_eq_true, show (true == false) = false from rfl, Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [Semiring.pow_succ, ← ih]; grind
/-- So a whole without a charge meets no such wave. -/
theorem neutral_whole (z zb : K) (h : z * zb = 1) (ends : List Bool) (n : ends.count true = ends.count false) :
    longWave z zb ends = 1 := by
  have e := long_wave z zb h ends
  rw [n] at e
  have p : ∀ k : Nat, z ^ k * zb ^ k = 1 := by
    intro k; induction k with
    | zero => grind
    | succ k ih => rw [Semiring.pow_succ, Semiring.pow_succ]; grind
  have q := p (ends.count false)
  grind
end

/-! ## What shuts a measurement out, and light from dock to dock -/

section
open Lean.Grind
variable {K : Type} [CommRing K]

/-- LEMMA "One photon at a slot" (ii): with the chance a at each of three slots, photons at n given slots and at no other have the
chance a^n (1 - a)^(3 - n), and the eight cases add up to one. -/
theorem three_slots (a : K) :
    (1 - a) * (1 - a) * (1 - a) + 3 * (a * (1 - a) * (1 - a)) + 3 * (a * a * (1 - a)) + a * a * a = 1 := by grind
/-- LEMMA "What shuts a measurement out" (i), (iv): one of the three ends is free but for the chance a^3, so both measurements of
a turn are free with the chance (1 - a^3)^2. -/
theorem one_end_free (a : K) :
    (1 - a) * (1 - a) * (1 - a) + 3 * (a * (1 - a) * (1 - a)) + 3 * (a * a * (1 - a)) = 1 - a * a * a := by grind
end

/-- The states of an electron's two dock links: each a pair of type (3, 2), which a swap distinguishes in six ways. -/
def dockStates : Nat := (3 * 2) * (3 * 2)
/-- n^M times the chance that a Markov chain which goes to each of n states alike at every step has not come back in M steps. -/
def notBack (n M : Nat) : Nat := (n - 1) ^ M
/-- n^M times the visits, on the mean, to one given other state in M steps and before the chain is back: at step i + 1, not back in
the i steps before, it goes there with the chance 1/n. -/
def visits (n : Nat) : Nat → Nat
  | 0 => 0
  | M + 1 => n * visits n M + notBack n M

/-- LEMMA "Light from dock to dock" (ii): each other state is visited once, on the mean, before the chain is back. After M steps the
mean is one less the chance of not being back, for every n above zero, so it goes to one. -/
theorem once_each (n : Nat) (h : 0 < n) : ∀ M, visits n M + notBack n M = n ^ M
  | 0 => rfl
  | M + 1 => by
    have ih := once_each n h M
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [visits, notBack, Nat.add_sub_cancel] at ih ⊢
    rw [Nat.pow_succ, Nat.pow_succ, ← ih]; grind

/-- n^M times the chance that the chain is back for the first time at step M, for M above zero: not back before, and then back with
the chance 1/n. -/
def firstBack (n M : Nat) : Nat := notBack n (M - 1)
/-- The two dock links have 36 states, 35 beside the one at the start, and they are back for the first time after the second
flight with the chance 35/1296. -/
theorem dock_states : dockStates = 36 ∧ dockStates - 1 = 35 ∧ firstBack dockStates 2 = 35 ∧ dockStates ^ 2 = 1296 := by decide

end Measurements
end ChainTheory
