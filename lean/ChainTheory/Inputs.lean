import ChainTheory.Coupling
import ChainTheory.Leptons
import ChainTheory.Cosmology
import ChainTheory.Neutrinos
import ChainTheory.Measurements

/- ChainTheory.Inputs: Part R, the inputs as hypotheses, and what each result needs.
   Checks Sec. S41 (Inputs) and the logic of the results in the table "What each result of Part R needs". -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part R. The inputs as hypotheses, and what each result needs -/

/-!
The paper's table of inputs takes the postulate clause by clause. Inputs 1 and 2 say what everything is made of and by what it is
distinguished; they are what the definitions of the other parts write down. The five that follow answer questions that numbers
turn on. Here each is a proposition, on quantities that carry no other law, and each result is a theorem whose hypotheses are
what it needs. Lean refuses a proof that takes a step from nowhere, so what a theorem uses beyond the definitions stands in its
statement. It is of three kinds.
  Input.*  one of the inputs 3a to 3d and 4, in the words of the table, priced there: light, place, order, whole, once.
  Step.*   a step that the paper derives in its text and Lean does not: it stands as a hypothesis with its place. These are
           the work that is left.
  Cited.*  a published theorem or relation that the paper cites.
`Rival.*` gives, for each input and for most steps, a world in which the other hypotheses of a result hold and this one fails,
and the result fails with it. So no input follows from those that it is used with, and none is idle.
What this part does not check: that a proposition says what the words of the table say (each has them in its docstring), and
the steps and citations themselves. Numbers are elements of any field of characteristic zero, with ln 2, pi, and the
exponential as symbols of which only the stated laws are used.
`Needs.lean` lists, from the statements as Lean holds them, what each result needs.
-/

namespace Inputs
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

/-- ln 2, pi, and the exponential: symbols, of which only the stated laws are used. -/
structure Const (K : Type) [Field K] where
  ln2 : K
  pi : K
  ex : K → K
  ln2_ne : ln2 ≠ 0
  pi_ne : pi ≠ 0

/-! ## R1. The quantities, part by part -/

/-- What a measurement finds of a thing, and in how many ways it lies across, with all that goes on in it unrecorded. -/
structure Thing (K : Type) where
  ways : K
  counts : K

/-- What measurements look for one at a time: the chances of all their finds together, and the chance that they are free to find. -/
structure Sought (K : Type) where
  found : K
  free : K

/-- Values at the bit scale and as measured, and the field theory's map between them. -/
structure Running (K : Type) where
  bit : Nat → K
  meas : Nat → K
  run : Nat → K → K

/-- The muon beside the electron: what the count of each finds, the mass of the pair in the muon's cloud, the docks' spacelike
momentum, where the cloud is cut off, what it brings, and the ratio of the masses. -/
structure Cloud (K : Type) where
  muon : Thing K
  electron : Thing K
  own : K
  docks : K
  cut : K
  dress : K → K
  ratio : K

/-- Where a closed qubit responds to the weak force: at its own place, or along its pairs. -/
inductive Where where
  | ownPlace
  | alongLink
deriving DecidableEq

/-- The couplings at the bit scale. -/
structure Couplings (K : Type) where
  responds : Where
  /-- the unit of charge, squared -/
  e2 : K
  /-- 1/g^2 of a level of the weak force before its ticks dress it -/
  bare : K
  /-- 1/g^2 of a level of color -/
  color : K
  /-- 1/g_2^2 and 1/g'^2, dressed -/
  weak : K
  hyper : K
  /-- the exchange energy of a closed qubit in a tick, in units of the temperature -/
  L : K
  /-- the energy to open a full site of dimension d, and the entropy that opening frees -/
  cost : Nat → K
  freed : Nat → K

/-- A swap and a measurement whose order no measurement fixes: the amplitude of the network in which the swap comes first, that of
the other network, the step of the turn that they leave, and the entry that both make. -/
structure TwoOrders (K : Type) where
  first : K
  second : K
  step : K
  entry : K

/-- A symmetric 2 x 2 matrix (x, y; y, z): a state of a qubit in the real plane, not normalized. -/
structure Sym2 (K : Type) where
  x : K
  y : K
  z : K

/-- What the vacuum contains: bodies, by the filling of their core, and relics. -/
structure Inventory where
  holds : Leptons.Piece × Leptons.Piece × Leptons.Piece → Prop
  holdsRelic : Prop
  /-- the orientation, ket or bra, that a relic's dark doublet would give it -/
  relicType : Option Bool

/-- Cuts, their area, and what crosses a local horizon. -/
structure Geometry (K : Type) where
  a : K
  /-- the area of a cut that severs n bits -/
  area : K → K
  /-- the scale at which couplings that no measurement fixes are taken, squared -/
  scale2 : K
  /-- the bits of surprisal of a boost charge Q that crosses, and the bits of pairs gained for them -/
  surprisal : K → K
  gained : K → K
  G : K

/-- A corner of a quark: the measurements that reach it, whether its every copy is taken, and what it counts. -/
structure Corners where
  measurements : Nat → Nat
  taken : Bool → Nat → Bool
  color : Bool → Nat → Nat
  ways : Bool → Nat → Nat

/-- A step along a line of links: whether it is a measurement, and whether the end's orientation, ket or bra, turns there. -/
structure LineStep where
  isMeasured : Bool
  turns : Bool

/-- The core ring: for each of its nine states (a, b), its weight, its phase, and whether it has color. -/
structure Ring (K : Type) where
  weight : Nat → Nat → K
  phase : Nat → Nat → K
  color : Nat → Nat → Bool
  /-- the weight of the one outcome in nine that joins the ring up -/
  outcome : K

/-- Inflation: the field at a count of units, the energy at a field, and the full relic's count. -/
structure Inflation (K : Type) where
  /-- the relic: its ways from dock to dock, and the pairs of its sphere that a unit takes -/
  relic : Thing K
  times : Nat
  H : K
  /-- the field squared at the count j -/
  field2 : K → K
  /-- the energy at a value of the field squared: a sum of radial powers, each a coefficient and an exponent -/
  terms : List (K × Int)
  /-- any radial power of the field but the two that are written out in `radialPower` -/
  other : Int → K → K
  jend : K
  mX2 : K

/-- The closings that end inflation. -/
structure Closings (K : Type) where
  /-- what the bits that serve one placement find, the closing of this placement -/
  sought : Sought K
  times : Nat
  /-- the Hubble rate, squared, where they come, and the horizon's bits there -/
  H2 : K
  bits : K
  /-- the weight of one state of a relic -/
  weight : K
  /-- the closings, by the placement of each -/
  places : List (List Nat)
  /-- the bits that serve one placement -/
  share : K
  /-- the relics that one closing leaves, on average, and the units of B-L -/
  relicsEach : K
  unitsEach : Int
  /-- the sign of the unit at each closing -/
  signs : List Int
  /-- the energy density of inflation's field there and of the plasma after -/
  before : K
  plasma : K

/-- The final horizon. -/
structure Horizon (K : Type) where
  alpha : K
  /-- the e-folds that its radius grows by, what the last photon's measurement finds on them, and the pairs that the path starts
from -/
  folds : K
  sought : Sought K
  start : Thing K
  /-- its count of bits -/
  count : K
  Lambda : K

/-- The light that an electron keeps, from dock to dock. -/
structure Flight (K : Type) where
  alpha : K
  /-- ln(M_a/m_e), and M_a/m_e -/
  efolds : K
  ratio : K
  passages : K
  sought : Sought K

/-! ## R2. The inputs, in the words of the paper's table -/

namespace Input

/-- 3a. "A number that no count gives is the one at which swaps find the most, one at a time." By the laws
of chances, the chances of all finds of one thing add up to no more than the chance that the measurements are free; the input says
that they come up to it. -/
def light {K : Type} (s : Sought K) : Prop := s.found = s.free

/-- 3b. "A qubit that two pairs share responds to a swap at its own place, and not along the pairs." -/
def place {K : Type} (c : Couplings K) : Prop := c.responds = .ownPlace

/-- 3c. "If the two orders of two swaps differ by a phase, they are two networks, one step of the phase apart, always in the same sense." So
where no measurement fixes the order, both count, and they add. -/
def order {K : Type} [Field K] (o : TwoOrders K) : Prop := o.second = o.step * o.first ∧ o.entry = o.first + o.second

/-- 3d. "What a swap finds, it finds whole, with all that goes on within it unrecorded, and each way across it counts as one, and as one
pair in the size of a horizon." A body at rest, or light, counts to its measurements by its ways alone, and to an uninterrupted measurement each way
counts as one pair outside. -/
def whole {K : Type} (t : Thing K) : Prop := t.counts = t.ways

/-- 4. "Once, at the start, pairs of two qubits share one quantum state, the same everywhere." These pairs are the ticks, and the number is
that of the times that they condense. -/
def once (times : Nat) : Prop := times = 1

end Input

/-! ## R3. Steps that the paper derives in its text, and citations -/

namespace Step

/-- Between records, a body is a local field: its measured values are its values at the bit scale, carried by the field
theory's running (Proposition "Unmeasured swaps"). -/
def fields {K : Type} (r : Running K) : Prop := ∀ c, r.meas c = r.run c (r.bit c)

/-- Two bodies in one cloud are one mass, and the mass of the pair cuts off the cloud (Lemma "Which body ends a cloud"). -/
def pairCuts {K : Type} (c : Cloud K) : Prop := c.cut = c.own

/-- The ways of a body from dock to dock are its S_1 at the one dock times that at the other (Theorem "What a number is"). -/
def bodyWays {K : Type} [Field K] (c : Cloud K) : Prop :=
  c.muon.ways = ((Leptons.networkM.firstPower 11 : Nat) : K) * ((Leptons.networkM.firstPower 11 : Nat) : K) ∧
  c.electron.ways = ((Leptons.networkE.firstPower 7 : Nat) : K) * ((Leptons.networkE.firstPower 7 : Nat) : K)

/-- Masses are as the counts, times what the cloud brings at its cutoff (Proposition "Mass identity"; Lemma "A cloud brings a
factor"). -/
def massIdentity {K : Type} [Field K] (k : Const K) (c : Cloud K) : Prop :=
  c.ratio = c.muon.counts / c.electron.counts * k.ex (c.dress c.cut)

/-- A level of a dark pair has one coupling, whatever the force: at the bit scale a level of color couples as a level of the weak force does
(Proposition "Level"). -/
def strand {K : Type} (c : Couplings K) : Prop := c.color = c.bare

/-- The weak pair's two ends share the unit of charge alike (Lemma "Balance"). -/
def weakPair {K : Type} [Field K] (c : Couplings K) : Prop := c.e2 ≠ 0 ∧ c.bare = 1 / (2 * c.e2)

/-- The dressing leaves the unit of charge as it is: 1/g_2^2 + 1/g'^2 = 1/e^2 (Sec. S15, Couplings). -/
def sameCharge {K : Type} [Field K] (c : Couplings K) : Prop := c.weak + c.hyper = 1 / c.e2

/-- A closed qubit's singlet lies 3/4 of the exchange energy below the mean, and opening it frees the two bits of its four
states (Sec. S15, Couplings). -/
def closedQubit {K : Type} [Field K] (k : Const K) (c : Couplings K) : Prop :=
  c.cost 2 = 3 / 4 * c.L ∧ c.freed 2 = 2 * k.ln2

/-- At its own place a closed qubit responds as a magnet does: 1/g_2^2 falls by its response, 1/(2 L) for each generator, with L
the exchange energy that keeps it closed; along its link, which has no length, it does not respond (Lemma "One qubit, one
turn"; Sec. S15, Couplings). -/
def magnet {K : Type} [Field K] (c : Couplings K) : Prop :=
  (c.responds = .ownPlace → c.weak = c.bare - 1 / (2 * c.L)) ∧ (c.responds = .alongLink → c.weak = c.bare)

/-- A closed qubit opens at the price of its bits: at the wedge's temperature the energy that opening takes is the entropy that
it frees (Sec. S15, Couplings). -/
def opens {K : Type} (c : Couplings K) : Prop := c.cost 2 = c.freed 2

/-- A state is one end of a filtered pair: reversible filters (p, q; r, s) at one end make every state of full support at the
other, and nothing else is one (Sec. S4, Measurement). -/
def filtered {K : Type} [Field K] (isState : Sym2 K → Prop) : Prop :=
  ∀ m, isState m ↔ ∃ p q r s : K, p * s - q * r ≠ 0 ∧ m = ⟨p * p + q * q, p * r + q * s, r * r + s * s⟩

/-- The vacuum is every body with its conjugate: it contains each filling of the core that is a body, and what has no orientation has no
conjugate (Proposition "Conjugates"). -/
def mirrors (v : Inventory) : Prop :=
  (∀ p ∈ Leptons.fillings, v.holds p ↔ Leptons.Body (Leptons.build p).measuredDocks.length) ∧
  (v.holdsRelic ↔ v.relicType.isSome = true)

/-- A relic has no dark doublet, and so no orientation (Sec. S34, Dark matter). -/
def relicHasNoType (v : Inventory) : Prop := v.relicType = none

/-- Area is the number of bits that a cut severs, and one bit of it is the scale of all that nothing fixes (Proposition
"Size"). -/
def unitOfArea {K : Type} [Field K] (g : Geometry K) : Prop := (∀ n, g.area n = g.a * n) ∧ g.scale2 * g.a = 1

/-- Gravity is one pair gained for each bit that crosses a horizon (Proposition "Area law"). -/
def areaLaw {K : Type} (g : Geometry K) : Prop := ∀ s, g.gained s = s

/-- A measurement can fix a link of dimensions d1 and d2 just where d1 d2 is six at most (Proposition "Measurement bound"; Lemma
"What the found pairs leave of a site"). -/
def measurementBound (measurable : Nat → Nat → Prop) : Prop := ∀ d1 d2, 2 ≤ d1 → 2 ≤ d2 → (measurable d1 d2 ↔ d1 * d2 ≤ 6)

/-- The value of a readout, a list of coefficients of square roots and a dimension, given the roots. -/
def readoutValue {K : Type} [Field K] (root : Nat → K) (d : List (Nat × Int) × Nat) : K :=
  d.1.foldr (fun t s => (t.2 : K) * root t.1 + s) 0 / (d.2 : K)
/-- The ways of light on a link of its own are the readout of the photon's elementary link (Lemma "A crossing counts its
ways"). With the input that light is found whole, they are its strength at zero momentum. -/
def lightWays {K : Type} [Field K] (root : Nat → K) (light : Thing K) : Prop :=
  light.ways = readoutValue root (Coupling.readout Coupling.objectWorld Coupling.objectTwoPoint)

/-- A corner whose every copy is taken is one state, with one color and one way (Lemma "Closed lines"). -/
def oneState (c : Corners) : Prop := ∀ up g, c.taken up g = true → c.color up g = 1 ∧ c.ways up g = 1

/-- The measurements that reach a quark's color qutrit are two, one, and none in the three generations; each fixes two of its three
colors, and k of them enter its three slots in 3!/(3 - k)! ways; and only at the first up quark do the measurements and the unit
take every copy of the corner (Sec. S20, Quarks). -/
def corners (c : Corners) : Prop :=
  (c.measurements 1 = 2 ∧ c.measurements 2 = 1 ∧ c.measurements 3 = 0) ∧
  (∀ up g, c.taken up g = true ↔ up = true ∧ g = 1) ∧
  (∀ up g, c.taken up g = false → c.color up g = 3 - 2 * c.measurements g ∧
    c.ways up g = (if c.measurements g = 2 then 6 else if c.measurements g = 1 then 3 else 1))

/-- An end is a ket or a bra until it is measured (Proposition "Ends"). -/
def ends (line : List LineStep) : Prop := ∀ s ∈ line, s.turns = true → s.isMeasured = true

/-- The links that all of the networks contain, in the same role and of the same genre: their ways, the sum of d d'. -/
def common : List Leptons.Network → Nat
  | [] => 0
  | w :: ws => ((List.range w.links.length).filter fun k =>
      ws.all fun v => decide (k < v.links.length) && v.genre (v.link k) == w.genre (w.link k)).foldl
        (fun s k => s + (w.genre (w.link k)).1 * (w.genre (w.link k)).2) 0

/-- A count that nothing can place at one of several networks is what all of them contain (Lemma "Shared count"). -/
def sharedCount (count : List Leptons.Network → Nat) : Prop := ∀ ws, count ws = common ws

/-- A turn at a full qutrit is a third of a turn, and at a full qubit a half: its step is a root of unity of the site's
dimension (Lemma "A turn at a full qutrit"). -/
def thirdOfATurn {K : Type} [Field K] (o : TwoOrders K) : Prop := 1 + o.step + o.step * o.step = 0
def halfATurn {K : Type} [Field K] (o : TwoOrders K) : Prop := 1 + o.step = 0

/-- The routes of the three neutral networks' units: an octet ring's end has color and crosses T's hub, whose label counts three, and a
plain pair passes no hub (Sec. S19, Neutrinos). -/
def route (color : Bool) (g : Nat) : Nat := if g = 3 then (if color then 3 else 0) else 1
/-- The first channel, the condensate's unit: electron, muon, tau (Sec. S19, Neutrinos). -/
def first (g : Nat) : Nat := if g = 1 then 0 else 1
/-- One outcome in nine joins the ring up (Theorem "Knowability" (d)). -/
def ringCloses {K : Type} [Field K] (r : Ring K) : Prop := r.outcome = 1 / 9
/-- The neutrinos' matrix, in units of its scale: the first channel and the nine states of the ring. -/
def matrix {K : Type} [Field K] (r : Ring K) (i j : Nat) : K :=
  ((first i : Nat) : K) * ((first j : Nat) : K) +
  ((List.range 3).flatMap fun a => (List.range 3).map fun b =>
    r.outcome * r.weight a b * r.phase a b * (((route (r.color a b) i : Nat) : K) * ((route (r.color a b) j : Nat) : K))).foldr
      (· + ·) 0

/-- A core ring is a singlet ring in one of its nine states and an octet ring, with a handedness, in the other eight. A singlet ring has
neither color nor handedness. The nine count alike, and the handedness, a third of a turn, is the same for every octet state (Lemma "A ring
is one site"). -/
def ring {K : Type} [Field K] (r : Ring K) (z : K) : Prop :=
  (∀ a b, a < 3 → b < 3 → r.weight a b = 1 / 9) ∧
  (∀ a b, a < 3 → b < 3 → (a, b) ≠ (0, 0) → r.phase a b = z ∧ r.color a b = true) ∧
  (r.phase 0 0 = 1 ∧ r.color 0 0 = false) ∧ (z ≠ 1 ∧ z * z * z = 1)

/-- A quantum is one unit, one to each e-fold, shared by a tick's four amplitudes: j units have 2 sqrt j times the spread
H/(2 pi) (Sec. S33, Inflation). -/
def quantum {K : Type} [Field K] (k : Const K) (c : Inflation K) : Prop :=
  ∀ j, c.field2 j = c.H * c.H / (k.pi * k.pi) * j

/-- The end is the only source of the slope of the energy: on the space of the tick's amplitudes every radial power in the
energy is harmonic (Lemma "The plateau in counts"). -/
def oneSource {K : Type} (c : Inflation K) : Prop :=
  ∀ t ∈ c.terms, Cosmology.radial (Cosmology.amplitudes 2 : Nat) t.2 = 0

/-- A radial power of the field, by the field squared: the exponents 0 and -2 written out. -/
def _root_.ChainTheory.Inputs.Inflation.power {K : Type} [Field K] (c : Inflation K) (p : Int) (x : K) : K :=
  if p = 0 then 1 else if p = -2 then 1 / x else c.other p x
def _root_.ChainTheory.Inputs.Inflation.energyAt {K : Type} [Field K] (c : Inflation K) (x : K) : K :=
  c.terms.foldr (fun t s => t.1 * c.power t.2 x + s) 0
/-- The energy far from the zero: the coefficient of the constant. -/
def _root_.ChainTheory.Inputs.Inflation.height {K : Type} [Field K] (c : Inflation K) : K :=
  c.terms.foldr (fun t s => (if t.2 = 0 then t.1 else 0) + s) 0

/-- What condenses once ends, and it ended when its count first came to the zero of its plateau, where it has no energy (Lemmas "Once, so it
ends" and "Where inflation ended"). -/
def endsAtZero {K : Type} [Field K] (c : Inflation K) : Prop := c.times = 1 → c.energyAt (c.field2 c.jend) = 0

/-- What condenses once ends, and by its end each placement of a relic had had one closing: the closings are the placements that keep the
relic's handedness (Lemma "What the end of inflation records"). -/
def eachPlacement {K : Type} (c : Closings K) : Prop := c.times = 1 → c.places = Cosmology.handedness

/-- The relic has a unit for each pair of its ways and each bit of its own sphere, of radius 1/m_X (Lemma "The plateau's
zero"): its ways from dock to dock are the 36^2 pairs of ways of its two measurements. -/
def fullRelic {K : Type} [Field K] (k : Const K) (g : Geometry K) (c : Inflation K) : Prop :=
  c.relic.ways = ((Cosmology.pairsOf Cosmology.arm).length : K) ∧
  g.area (c.relic.counts * c.jend) = 4 * k.pi / c.mX2

/-- The relic's price: m_X^2 = M_a^2 (36^2/S^2)^2, S the dimension of the space of the coupling's measured ends (Sec. S34, Dark matter; its
count is `Cosmology.relic_price`). -/
def relicPrice {K : Type} [Field K] (g : Geometry K) (c : Inflation K) : Prop :=
  c.mX2 * ((Cosmology.register : K) ^ 4) = g.scale2 * (((Cosmology.pairsOf Cosmology.arm).length : K) ^ 2)

/-- A closing is one particle of spin 1/2, ordinary matter or, at its weight, a relic: each of a relic's two states of spin is
filled at that weight, and matter of half-integer spin without color is one unit of B-L (Sec. S30, Horizons). -/
def closing {K : Type} [Field K] (c : Closings K) : Prop := c.relicsEach = 2 * c.weight ∧ c.unitsEach = 1

/-- The horizon's bits serve the placements alike, and the bits of one placement find its closing, each at the weight of one
state; they exclude each other, so the chances add, and the measurement is free (Lemma "Together or apart"). -/
def bitsServe {K : Type} [Field K] (c : Closings K) : Prop :=
  c.share * (c.places.length : K) = c.bits ∧ c.sought.found = c.share * c.weight ∧ c.sought.free = 1

/-- One closing leaves one unit (Sec. S35, Baryogenesis). -/
def oneEach {K : Type} (c : Closings K) : Prop := c.signs.length = c.places.length

/-- The units have one sign (Proposition "One sign"; Sec. S35, Baryogenesis). -/
def oneSign {K : Type} (c : Closings K) : Prop := ∃ s : Int, (s = 1 ∨ s = -1) ∧ ∀ t ∈ c.signs, t = s

/-- Inflation began at least eight e-folds before anything that we see (Sec. S32, Beginning). -/
def beganEarly (before : Nat) : Prop := 8 ≤ before
/-- A curvature that a stretch of n e-folds leaves falls by more than 2^(2 n), since e > 2 (Sec. S33, Inflation). -/
def stretched (before invCurvature : Nat) : Prop := 2 ^ (2 * before) ≤ invCurvature

/-- All of its energy became heat (Lemma "The heat takes the least time"). -/
def allHeat {K : Type} (c : Closings K) : Prop := c.plasma = c.before

/-- Light passes once in each e-fold of a path that grows, at the chance alpha(0) (Lemmas "Alike on the way" and "Light that is
recorded once"), and the measurement of the last photon is free. -/
def lastPhoton {K : Type} [Field K] (h : Horizon K) : Prop := h.sought.found = h.alpha * h.folds ∧ h.sought.free = 1

/-- The last photon leaves an electron, whose two docks each have the count that all charged networks share; its path starts at the pairs
that this body counts as, and the pairs of a sphere grow as the square of its radius (Lemma "Held or out"). -/
def fromTwoDocks {K : Type} [Field K] (k : Const K) (count : List Leptons.Network → Nat) (h : Horizon K) : Prop :=
  h.start.ways = ((count [Leptons.networkE, Leptons.networkM, Leptons.networkT] : Nat) : K) *
    ((count [Leptons.networkE, Leptons.networkM, Leptons.networkT] : Nat) : K) ∧
  h.count = h.start.counts * (k.ex h.folds * k.ex h.folds)

/-- The light that an electron keeps passes once for each other state of its two dock links (`Measurements.dockStates`), and once to each
e-fold on the way out from the side of a bit to the size of the electron and back; on each passage it is found with the chance alpha(0)
(Lemma "Light from dock to dock"). -/
def dockToDock {K : Type} [Field K] (k : Const K) (f : Flight K) : Prop :=
  f.passages = ((Measurements.dockStates - 1 : Nat) : K) + 2 * f.efolds ∧ f.sought.found = f.alpha * f.passages ∧ f.ratio = k.ex f.efolds

/-- Three photons at the qutrit outside shut the measurement on one side of a turn, with the chance alpha(0)^3, so both
measurements are free with the chance (1 - alpha(0)^3)^2 (Lemma "What shuts a measurement out"). -/
def bothFree {K : Type} [Field K] (f : Flight K) : Prop :=
  f.sought.free = (1 - f.alpha * f.alpha * f.alpha) * (1 - f.alpha * f.alpha * f.alpha)

end Step

namespace Cited

/-- Unruh; Bisognano and Wichmann: a boost charge Q crossing a horizon carries 2 pi Q of entropy, 2 pi Q/ln 2 bits. -/
def unruh {K : Type} [Field K] (k : Const K) (g : Geometry K) : Prop := ∀ Q, g.surprisal Q = 2 * k.pi * Q / k.ln2
/-- Raychaudhuri; Jacobson: with Newton's constant G the area that a horizon gains is 8 pi G times the boost charge. -/
def jacobson {K : Type} [Field K] (k : Const K) (g : Geometry K) : Prop :=
  ∀ Q, g.area (g.gained (g.surprisal Q)) = 8 * k.pi * g.G * Q
/-- Friedmann: in flat space 8 pi G rho = 3 H^2. -/
def friedmann {K : Type} [Field K] (k : Const K) (g : Geometry K) (c : Closings K) : Prop :=
  8 * k.pi * g.G * c.before = 3 * c.H2
/-- The sphere of a horizon of radius 1/H. -/
def hubbleSphere {K : Type} [Field K] (k : Const K) (g : Geometry K) (c : Closings K) : Prop :=
  g.area c.bits = 4 * k.pi / c.H2
/-- De Sitter: the horizon of a space of cosmological constant Lambda has the area 12 pi/Lambda. -/
def deSitter {K : Type} [Field K] (k : Const K) (g : Geometry K) (h : Horizon K) : Prop :=
  g.area h.count = 12 * k.pi / h.Lambda

end Cited

/-! ## R4. The results, each with what it needs -/

namespace Result
variable {K : Type} [Field K] [IsCharP K 0]

omit [Field K] [IsCharP K 0] in
/-- A measured value is the field theory's running of the value at the bit scale. -/
theorem measured (r : Running K) (h : Step.fields r) (c : Nat) : r.meas c = r.run c (r.bit c) := h c

omit [IsCharP K 0] in
/-- m_mu/m_e = (963/67)^2 times what the cloud brings at the pair's own mass. -/
theorem muon (k : Const K) (c : Cloud K) (i1 : Input.whole c.muon) (i2 : Input.whole c.electron) (s1 : Step.bodyWays c)
    (s2 : Step.massIdentity k c) (s3 : Step.pairCuts c) :
    c.ratio = 963 * 963 / (67 * 67) * k.ex (c.dress c.own) := by
  have e1 : Leptons.networkM.firstPower 11 = 963 := by decide +kernel
  have e2 : Leptons.networkE.firstPower 7 = 67 := by decide +kernel
  obtain ⟨w1, w2⟩ := s1
  unfold Input.whole at i1 i2; unfold Step.massIdentity at s2; unfold Step.pairCuts at s3
  rw [e1] at w1; rw [e2] at w2
  rw [s2, s3, i1, i2, w1, w2]
  simp only [← Semiring.ofNat_eq_natCast]

/-- alpha_s = 2 alpha at the bit scale. -/
theorem color (c : Couplings K) (s1 : Step.strand c) (s2 : Step.weakPair c) : 1 / c.color = 2 * c.e2 := by
  obtain ⟨h, e⟩ := s2; unfold Step.strand at s1; grind

/-- Unequal weights: a filtered pair with amplitudes p and q is a state, and its first outcome has the chance p^2/(p^2 + q^2),
its trace being p^2 + q^2 (Born's rule). -/
theorem born (isState : Sym2 K → Prop) (s : Step.filtered isState) (p q : K) (hp : p ≠ 0) (hq : q ≠ 0) :
    isState ⟨p * p, 0, q * q⟩ := by
  refine (s _).mpr ⟨p, 0, 0, q, ?_, ?_⟩
  · grind
  · simp only [Sym2.mk.injEq]; grind

/-- What the vacuum contains are the networks E, M, and T, three generations, and no relic. -/
theorem generations (v : Inventory) (s1 : Step.mirrors v) (s2 : Step.relicHasNoType v) :
    (∀ p ∈ Leptons.fillings, v.holds p ↔
      ∃ g ∈ [1, 2, 3], ∃ perm : List Nat, Leptons.relabels perm (Leptons.build p) (Leptons.generation g) = true) ∧
    ¬ v.holdsRelic := by
  refine ⟨fun p hp => (s1.1 p hp).trans (Leptons.three_generations p hp), fun h => ?_⟩
  have := s1.2.mp h
  rw [s2] at this; exact absurd this (by decide)

/-- G = a/(4 ln 2), and so G M_a^2 = 1/(4 ln 2). -/
theorem newton (k : Const K) (g : Geometry K) (s1 : Step.unitOfArea g) (s2 : Step.areaLaw g) (c1 : Cited.unruh k g)
    (c2 : Cited.jacobson k g) : g.G = g.a / (4 * k.ln2) ∧ g.G * g.scale2 = 1 / (4 * k.ln2) := by
  have h := c2 1
  rw [s2, c1, s1.1] at h
  have l := k.ln2_ne; have p := k.pi_ne; have s := s1.2
  constructor <;> grind

/-- The size of G: alpha(0) (35 + 2 ln(M_a/m_e)) = (1 - alpha(0)^3)^2, and with it G m_e^2 = 1/(4 ln 2 (M_a/m_e)^2). -/
theorem newton_by_light (k : Const K) (g : Geometry K) (f : Flight K) (i : Input.light f.sought) (s1 : Step.unitOfArea g)
    (s2 : Step.areaLaw g) (s3 : Step.dockToDock k f) (s4 : Step.bothFree f) (c1 : Cited.unruh k g) (c2 : Cited.jacobson k g)
    (h0 : k.ex f.efolds ≠ 0) :
    f.alpha * (35 + 2 * f.efolds) = (1 - f.alpha * f.alpha * f.alpha) * (1 - f.alpha * f.alpha * f.alpha) ∧
    g.G * (g.scale2 / (f.ratio * f.ratio)) = 1 / (4 * k.ln2 * (k.ex f.efolds * k.ex f.efolds)) := by
  have G := (newton k g s1 s2 c1 c2).2
  obtain ⟨p, q, r⟩ := s3
  unfold Input.light at i; unfold Step.bothFree at s4
  have e : ((Measurements.dockStates - 1 : Nat) : K) = 35 := by
    have : Measurements.dockStates - 1 = 35 := by decide
    rw [this]; exact (Semiring.ofNat_eq_natCast 35).symm
  rw [e] at p
  have l := k.ln2_ne
  refine ⟨by rw [← p, ← q, i, s4], ?_⟩
  rw [r]; grind

/-- A horizon that severs n bits has the entropy n ln 2 = A/4G. -/
theorem entropy (k : Const K) (g : Geometry K) (s1 : Step.unitOfArea g) (s2 : Step.areaLaw g) (c1 : Cited.unruh k g)
    (c2 : Cited.jacobson k g) (n : K) : n * k.ln2 = g.area n / (4 * g.G) := by
  have h := (newton k g s1 s2 c1 c2).1
  have l := k.ln2_ne; have s := s1.2
  rw [s1.1, h]
  have a0 : g.a ≠ 0 := by intro e; rw [e] at s; grind
  grind

/-- Of the pairs of dimensions two to four a measurement fixes (2, 2) and (2, 3) alone; the other four types are dark. -/
theorem dark (measurable : Nat → Nat → Prop) (s : Step.measurementBound measurable) :
    measurable 2 2 ∧ measurable 2 3 ∧ ¬ measurable 3 3 ∧ ¬ measurable 2 4 ∧ ¬ measurable 3 4 ∧ ¬ measurable 4 4 := by
  refine ⟨(s 2 2 ?_ ?_).mpr ?_, (s 2 3 ?_ ?_).mpr ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> try decide
  · exact absurd ((s 3 3 (by decide) (by decide)).mp h) (by decide)
  · exact absurd ((s 2 4 (by decide) (by decide)).mp h) (by decide)
  · exact absurd ((s 3 4 (by decide) (by decide)).mp h) (by decide)
  · exact absurd ((s 4 4 (by decide) (by decide)).mp h) (by decide)

/-- The fine-structure constant's link: under the measurement bound the one type of link that acts on the charge is (2, 3). -/
theorem coupling_link (measurable : Nat → Nat → Prop) (s : Step.measurementBound measurable)
    (d1 d2 : Nat) (h1 : 2 ≤ d1) (h2 : 2 ≤ d2) (hr : measurable d1 d2) (hq : Coupling.actingCharge d1 d2) :
    (d1 = 2 ∧ d2 = 3) ∨ (d1 = 3 ∧ d2 = 2) :=
  Coupling.selection_under_measurement_bound measurable s d1 d2 h1 h2 hr hq

omit [IsCharP K 0] in
/-- alpha(0) = (79 + 48 sqrt 2 + 42 sqrt 3 + 3 sqrt 6)/31104: light on a link of its own, found whole, counts by its ways. -/
theorem fine_structure (root : Nat → K) (light : Thing K) (h1 : root 1 = 1) (h6 : root 6 = root 2 * root 3)
    (i : Input.whole light) (s : Step.lightWays root light) :
    light.counts = (79 + 48 * root 2 + 42 * root 3 + 3 * (root 2 * root 3)) / 31104 := by
  unfold Input.whole at i; unfold Step.lightWays at s
  rw [i]
  rw [Coupling.main.2.2.2.2] at s
  rw [s, ← h6]
  simp only [Step.readoutValue, List.foldr_cons, List.foldr_nil, h1]
  have a : ((79 : Int) : K) = 79 := (Ring.intCast_ofNat 79)
  have b : ((48 : Int) : K) = 48 := (Ring.intCast_ofNat 48)
  have c : ((42 : Int) : K) = 42 := (Ring.intCast_ofNat 42)
  have d : ((3 : Int) : K) = 3 := (Ring.intCast_ofNat 3)
  have e : ((31104 : Nat) : K) = 31104 := (Semiring.ofNat_eq_natCast 31104).symm
  rw [a, b, c, d, e]; grind

/-- The colors left open and the configurations: up-type quarks (1, 1), (1, 3), (3, 1), down-type quarks (0, 6), (1, 3), (3, 1); the zero is
3 - 4, no less than none (natural numbers). -/
theorem quark_counts (c : Corners) (s0 : Step.oneState c) (s : Step.corners c) :
    [true, false].map (fun up => [1, 2, 3].map fun g => (c.color up g, c.ways up g)) =
      [[(1, 1), (1, 3), (3, 1)], [(0, 6), (1, 3), (3, 1)]] := by
  obtain ⟨⟨r1, r2, r3⟩, t, o⟩ := s
  have f : ∀ up g, ¬ (up = true ∧ g = 1) → c.taken up g = false := fun up g h => by
    cases e : c.taken up g with
    | false => rfl
    | true => exact absurd ((t up g).mp e) h
  have a := s0 true 1 ((t true 1).mpr ⟨rfl, rfl⟩)
  have b2 := o true 2 (f _ _ (by simp)); have b3 := o true 3 (f _ _ (by simp))
  have d1 := o false 1 (f _ _ (by simp)); have d2 := o false 2 (f _ _ (by simp)); have d3 := o false 3 (f _ _ (by simp))
  simp only [r1, r2, r3] at b2 b3 d1 d2 d3
  simp [a.1, a.2, b2.1, b2.2, b3.1, b3.2, d1.1, d1.2, d2.1, d2.2, d3.1, d3.2]

/-- An entry whose order no measurement fixes, at a qutrit: with a a turn's step w, 1 + w + w^2 = 0, it is -w^2 times the one
network. So its cube is that of the one network turned in sign: the two orders have the size of one, and turn its phase by a
sixth. -/
theorem open_order (o : TwoOrders K) (i : Input.order o) (s : Step.thirdOfATurn o) :
    o.entry = -(o.step * o.step) * o.first ∧ o.entry * o.entry * o.entry = -(o.first * o.first * o.first) := by
  obtain ⟨a, b⟩ := i; unfold Step.thirdOfATurn at s
  rw [b, a]; constructor <;> grind

omit [IsCharP K 0] in
/-- At a qubit the two orders add up to nothing, so the known there has to fix the order. -/
theorem qubit_order (o : TwoOrders K) (i : Input.order o) (s : Step.halfATurn o) : o.entry = 0 := by
  obtain ⟨a, b⟩ := i; unfold Step.halfATurn at s
  rw [b, a]; grind

/-- Along a line that no measurement meets, an end keeps its orientation: one kind of end from dock to dock, one Dirac fermion. -/
theorem type_kept (line : List LineStep) (s0 : Step.ends line) (unmeasured : ∀ s ∈ line, s.isMeasured = false) (t : Bool) :
    line.foldl (fun u s => if s.turns then !u else u) t = t := by
  induction line generalizing t with
  | nil => rfl
  | cons s l ih =>
    have hs : s.turns = false := by
      cases e : s.turns with
      | false => rfl
      | true => have := s0 s (by simp) e; rw [unmeasured s (by simp)] at this; exact absurd this (by decide)
    rw [List.foldl_cons, hs]
    exact ih (fun x hx => s0 x (by simp [hx])) (fun x hx => unmeasured x (by simp [hx])) t

/-- The count that the three networks share is the electron's own S_1, 67. -/
theorem shared_count (count : List Leptons.Network → Nat) (s : Step.sharedCount count) :
    count [Leptons.networkE, Leptons.networkM, Leptons.networkT] = 67 ∧ Leptons.networkE.firstPower 7 = 67 := by
  refine ⟨?_, by decide +kernel⟩
  rw [s]; decide +kernel

/-- 1/g_2^2 = 1/(2 e^2) - 3/(16 ln 2), 1/g'^2 = 1/(2 e^2) + 3/(16 ln 2), and sin^2 theta_W = e^2/g_2^2 =
1/2 - 3 e^2/(16 ln 2) at the bit scale. -/
theorem weak_angle (k : Const K) (c : Couplings K) (i : Input.place c) (s1 : Step.weakPair c) (s2 : Step.closedQubit k c)
    (s3 : Step.opens c) (s4 : Step.magnet c) (s5 : Step.sameCharge c) :
    c.weak = 1 / (2 * c.e2) - 3 / (16 * k.ln2) ∧ c.hyper = 1 / (2 * c.e2) + 3 / (16 * k.ln2) ∧
    c.e2 * c.weak = 1 / 2 - 3 * c.e2 / (16 * k.ln2) := by
  obtain ⟨e0, b⟩ := s1; obtain ⟨x1, x2⟩ := s2
  have x3 := s4.1 i; unfold Step.opens at s3; unfold Step.sameCharge at s5
  rw [x1, x2] at s3
  have l := k.ln2_ne
  have L0 : c.L ≠ 0 := by intro e; rw [e] at s3; grind
  have w : c.weak = 1 / (2 * c.e2) - 3 / (16 * k.ln2) := by grind
  refine ⟨w, ?_, ?_⟩
  · have : c.hyper = 1 / c.e2 - c.weak := by grind
    rw [this, w]; grind
  · rw [w]; grind

/-- The neutrinos' matrix: kappa = 8/81 and the neutrinos' matrix, CSD(3), u u^T + kappa (z v v^T + (1/8) w w^T), u = (0, 1, 1), v = (1, 1,
3), w = (1, 1, 0), with z a third of a turn. -/
theorem neutrino_matrix (r : Ring K) (z : K) (s0 : Step.ring r z) (s : Step.ringCloses r) :
    ∀ i j, 1 ≤ i → i ≤ 3 → 1 ≤ j → j ≤ 3 → Step.matrix r i j =
      ((Step.first i : Nat) : K) * ((Step.first j : Nat) : K) +
      8 / 81 * (z * (((Step.route true i : Nat) : K) * ((Step.route true j : Nat) : K)) +
        1 / 8 * (((Step.route false i : Nat) : K) * ((Step.route false j : Nat) : K))) := by
  intro i j _ _ _ _
  obtain ⟨w, o, ⟨c1, c2⟩, _⟩ := s0
  unfold Step.ringCloses at s
  have w00 := w 0 0 (by decide) (by decide); have w01 := w 0 1 (by decide) (by decide); have w02 := w 0 2 (by decide) (by decide)
  have w10 := w 1 0 (by decide) (by decide); have w11 := w 1 1 (by decide) (by decide); have w12 := w 1 2 (by decide) (by decide)
  have w20 := w 2 0 (by decide) (by decide); have w21 := w 2 1 (by decide) (by decide); have w22 := w 2 2 (by decide) (by decide)
  have o01 := o 0 1 (by decide) (by decide) (by decide); have o02 := o 0 2 (by decide) (by decide) (by decide)
  have o10 := o 1 0 (by decide) (by decide) (by decide); have o11 := o 1 1 (by decide) (by decide) (by decide)
  have o12 := o 1 2 (by decide) (by decide) (by decide); have o20 := o 2 0 (by decide) (by decide) (by decide)
  have o21 := o 2 1 (by decide) (by decide) (by decide); have o22 := o 2 2 (by decide) (by decide) (by decide)
  simp only [Step.matrix, List.range, List.range.loop, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.append_nil, List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil, w00, w01, w02, w10, w11, w12, w20, w21,
    w22, o01.1, o01.2, o02.1, o02.2, o10.1, o10.2, o11.1, o11.2, o12.1, o12.2, o20.1, o20.2, o21.1, o21.2, o22.1, o22.2, c1, c2, s]
  grind

omit [IsCharP K 0] in
/-- A sum of harmonic radial powers on the tick's amplitudes is a constant and a term in one over the field squared. -/
theorem harmonic (c : Inflation K) (s : Step.oneSource c) :
    ∃ B : K, ∀ x, c.energyAt x = c.height + B * (1 / x) := by
  have key : ∀ l : List (K × Int), (∀ t ∈ l, Cosmology.radial (Cosmology.amplitudes 2 : Nat) t.2 = 0) →
      ∃ B : K, ∀ x, l.foldr (fun t s => t.1 * c.power t.2 x + s) 0 =
        l.foldr (fun t s => (if t.2 = 0 then t.1 else 0) + s) 0 + B * (1 / x) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨0, fun x => by simp only [List.foldr_nil]; grind⟩
    | cons t l ih =>
      intro h
      obtain ⟨B, hB⟩ := ih (fun u hu => h u (by simp [hu]))
      have ht : t.2 = 0 ∨ t.2 = -2 := (Cosmology.tick_tilt.2.1 t.2).mp (h t (by simp))
      rcases ht with e | e
      · refine ⟨B, fun x => ?_⟩
        rw [List.foldr_cons, List.foldr_cons, hB x, e]; simp only [Inflation.power]; grind
      · refine ⟨B + t.1, fun x => ?_⟩
        rw [List.foldr_cons, List.foldr_cons, hB x, e]; simp only [Inflation.power]; grind
  exact key c.terms s

/-- The plateau, V = V_0 (1 - mu^2/phi^2) with mu^2 = (H/pi)^2 j_end. -/
theorem plateau (k : Const K) (c : Inflation K) (i : Input.once c.times) (s1 : Step.quantum k c) (s2 : Step.oneSource c)
    (s3 : Step.endsAtZero c) (hH : c.H ≠ 0) (hj : c.jend ≠ 0) (x : K) :
    c.energyAt x = c.height * (1 - c.H * c.H / (k.pi * k.pi) * c.jend / x) := by
  obtain ⟨B, hB⟩ := harmonic c s2
  have z := s3 i; rw [hB, s1] at z
  have p := k.pi_ne
  rw [hB x]
  have n : c.H * c.H / (k.pi * k.pi) * c.jend ≠ 0 := by grind
  have e : B = -c.height * (c.H * c.H / (k.pi * k.pi) * c.jend) := by grind
  rw [e]; grind

/-- The tilt's exponent, q = 2 - 2/n = 3/2 on the tick's n = 4 amplitudes. -/
theorem tilt : 2 * (Cosmology.tilt (Cosmology.amplitudes 2)).1 = 3 * (Cosmology.tilt (Cosmology.amplitudes 2)).2 :=
  Cosmology.tick_tilt.2.2

/-- j_end = 4 pi 12^8. -/
theorem zero_of_the_plateau (k : Const K) (g : Geometry K) (c : Inflation K) (i : Input.whole c.relic)
    (s1 : Step.unitOfArea g) (s2 : Step.fullRelic k g c) (s3 : Step.relicPrice g c) (hm : c.mX2 ≠ 0) :
    c.jend = 4 * k.pi * 12 ^ 8 := by
  obtain ⟨w, q⟩ := s2
  unfold Input.whole at i; rw [i, w, s1.1] at q
  have p := s1.2; unfold Step.relicPrice at s3
  have e1 : (Cosmology.pairsOf Cosmology.arm).length = 1296 := by decide +kernel
  have e2 : Cosmology.register = 31104 := by decide +kernel
  rw [e1] at q s3; rw [e2] at s3
  have f1 : ((1296 : Nat) : K) = 1296 := (Semiring.ofNat_eq_natCast 1296).symm
  have f2 : ((31104 : Nat) : K) = 31104 := (Semiring.ofNat_eq_natCast 31104).symm
  rw [f1] at q s3; rw [f2] at s3
  grind

/-- Twelve closings, N_e e^(-S) = 12, and with the horizon's area 4 pi e^(-S) = 12 a H_e^2. -/
theorem end_of_inflation (k : Const K) (g : Geometry K) (c : Closings K) (i1 : Input.once c.times)
    (i2 : Input.light c.sought) (s1 : Step.unitOfArea g) (s2 : Step.eachPlacement c) (s3 : Step.bitsServe c)
    (c1 : Cited.hubbleSphere k g c) (hH : c.H2 ≠ 0) :
    c.places.length = 12 ∧ c.bits * c.weight = 12 ∧ 4 * k.pi * c.weight = 12 * g.a * c.H2 := by
  have p := s2 i1
  obtain ⟨b, w, fr⟩ := s3
  unfold Input.light at i2; rw [w, fr] at i2
  have e : Cosmology.handedness.length = 12 := by decide +kernel
  unfold Cited.hubbleSphere at c1; rw [s1.1] at c1
  rw [p, e] at b
  have f : ((12 : Nat) : K) = 12 := (Semiring.ofNat_eq_natCast 12).symm
  rw [f] at b
  refine ⟨by rw [p, e], ?_, ?_⟩ <;> grind

omit [IsCharP K 0] in
/-- The relics number 24 e^(-S) for each horizon. -/
theorem relics (c : Closings K) (i : Input.once c.times) (s1 : Step.eachPlacement c) (s2 : Step.closing c) :
    (c.places.length : K) * c.relicsEach = 24 * c.weight := by
  have e : Cosmology.handedness.length = 12 := by decide +kernel
  rw [s1 i, e, s2.1, ← Semiring.ofNat_eq_natCast]; grind

omit [IsCharP K 0] in
/-- The closings make twelve units of B-L, of one sign. -/
theorem matter_excess (c : Closings K) (i : Input.once c.times) (s1 : Step.eachPlacement c) (s2 : Step.closing c)
    (s3 : Step.oneSign c) (s4 : Step.oneEach c) :
    (c.signs.foldr (fun t u => t * c.unitsEach + u) 0).natAbs = 12 := by
  have e : Cosmology.handedness.length = 12 := by decide +kernel
  have n : c.signs.length = 12 := by rw [s4, s1 i, e]
  obtain ⟨σ, hσ, ha⟩ := s3
  have key : ∀ l : List Int, (∀ t ∈ l, t = σ) → l.foldr (fun t u => t * c.unitsEach + u) 0 = σ * l.length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons t l ih =>
      intro h
      rw [List.foldr_cons, ih (fun u hu => h u (by simp [hu])), h t (by simp), s2.2, List.length_cons]
      grind
  rw [key _ ha, n]
  rcases hσ with h | h <;> rw [h] <;> decide

omit [IsCharP K 0] in
/-- The plasma's energy at the start: 8 pi G rho = 3 H_e^2. -/
theorem plasma (k : Const K) (g : Geometry K) (c : Closings K) (s : Step.allHeat c) (c1 : Cited.friedmann k g c) :
    8 * k.pi * g.G * c.plasma = 3 * c.H2 := by rw [s]; exact c1

/-- Space is flat to us: the curvature is less than one part in 2^16. -/
theorem flat (before inv : Nat) (s1 : Step.beganEarly before) (s2 : Step.stretched before inv) : 65536 ≤ inv := by
  unfold Step.beganEarly at s1; unfold Step.stretched at s2
  have : 2 ^ 16 ≤ 2 ^ (2 * before) := Nat.pow_le_pow_right (by decide) (by omega)
  have e : (2 : Nat) ^ 16 = 65536 := by decide
  omega

/-- G Lambda = 3 pi/(67^2 ln 2 e^(2/alpha(0))). -/
theorem cosmological_constant (k : Const K) (g : Geometry K) (h : Horizon K) (count : List Leptons.Network → Nat)
    (i1 : Input.light h.sought) (i2 : Input.whole h.start) (s1 : Step.unitOfArea g) (s2 : Step.areaLaw g)
    (s3 : Step.sharedCount count) (s4 : Step.lastPhoton h) (s5 : Step.fromTwoDocks k count h)
    (c1 : Cited.unruh k g) (c2 : Cited.jacobson k g) (c3 : Cited.deSitter k g h) (hL : h.Lambda ≠ 0) :
    g.G * h.Lambda * (67 * 67 * k.ln2 * (k.ex (1 / h.alpha) * k.ex (1 / h.alpha))) = 3 * k.pi := by
  have G := (newton k g s1 s2 c1 c2).1
  obtain ⟨p, q⟩ := s4; obtain ⟨w, n⟩ := s5
  unfold Input.light at i1; rw [p, q] at i1
  have f : h.folds = 1 / h.alpha := by grind
  unfold Input.whole at i2; unfold Cited.deSitter at c3
  rw [s1.1] at c3
  rw [(shared_count count s3).1, ← Semiring.ofNat_eq_natCast] at w
  rw [n, i2, w, f] at c3
  have l := k.ln2_ne
  rw [G]; grind

end Result

/-! ## R5. A rival world for each input, and for most steps -/

/-!
In each the steps and the citations that the result uses hold, with every other input that it uses; the one at hand fails, and
the result with it. Numbers are rational, with ln 2 and pi standing at 1 and the exponential at x + 1, which the results allow,
since they use no more of them than that ln 2 and pi are not zero. The rivals of the inputs come first; they are those of the
paper's tables "Pair or swap" and "The alternatives".
-/

namespace Rival

def k0 : Const Rat := ⟨1, 1, fun x => x + 1, by decide, by decide⟩
/-- The intended geometry at a = 1: G = 1/4. -/
def g0 : Geometry Rat := ⟨1, fun n => n, 1, fun q => 2 * q, fun s => s, 1 / 4⟩

theorem g0_holds : Step.unitOfArea g0 ∧ Step.areaLaw g0 ∧ Cited.unruh k0 g0 ∧ Cited.jacobson k0 g0 := by
  refine ⟨⟨fun n => ?_, ?_⟩, fun s => rfl, fun q => ?_, fun q => ?_⟩ <;> simp only [g0, k0] <;> grind

/-- The electron's 67, as the count that all charged networks share. -/
theorem common_67 : Step.common [Leptons.networkE, Leptons.networkM, Leptons.networkT] = 67 :=
  (Result.shared_count Step.common fun _ => rfl).1

/-- 3a, on the final horizon. On half of the path perhaps no photon crosses, and the laws of chances allow it: the finds come up to
one half, and G Lambda is another number. -/
theorem light : ∃ h : Horizon Rat, Input.whole h.start ∧ Step.sharedCount Step.common ∧ Step.lastPhoton h ∧
    Step.fromTwoDocks k0 Step.common h ∧ Cited.deSitter k0 g0 h ∧ ¬ Input.light h.sought ∧ h.sought.found ≤ h.sought.free ∧
    g0.G * h.Lambda * (67 * 67 * k0.ln2 * (k0.ex (1 / h.alpha) * k0.ex (1 / h.alpha))) ≠ 3 * k0.pi := by
  refine ⟨⟨1, 1 / 2, ⟨1 / 2, 1⟩, ⟨67 * 67, 67 * 67⟩, 67 * 67 * (3 / 2 * (3 / 2)), 12 / (67 * 67 * (3 / 2 * (3 / 2)))⟩,
    rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Step.lastPhoton]; decide +kernel
  · simp only [Step.fromTwoDocks, common_67, k0]; decide +kernel
  · simp only [Cited.deSitter, g0, k0]; decide +kernel
  · simp only [Input.light]; decide +kernel
  · decide +kernel
  · decide +kernel

/-- 3b. The qubit responds along its link, which has no length, so not at all: sin^2 theta_W is one half at the bit scale. -/
theorem place : ∃ c : Couplings Rat, Step.weakPair c ∧ Step.closedQubit k0 c ∧ Step.opens c ∧ Step.magnet c ∧ Step.sameCharge c ∧
    ¬ Input.place c ∧ c.e2 * c.weak = 1 / 2 ∧ c.e2 * c.weak ≠ 1 / 2 - 3 * c.e2 / (16 * k0.ln2) := by
  refine ⟨⟨.alongLink, 1, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 8 / 3, fun _ => 2, fun _ => 2⟩, ?_, ?_, rfl, ⟨fun h => ?_, fun _ => rfl⟩, ?_,
    fun h => ?_, ?_, ?_⟩
  · simp only [Step.weakPair]; decide +kernel
  · simp only [Step.closedQubit, k0]; decide +kernel
  · exact absurd h (by decide)
  · simp only [Step.sameCharge]; decide +kernel
  · simp only [Input.place] at h; exact absurd h (by decide)
  · decide +kernel
  · simp only [k0]; decide +kernel

/-- 3c. The two orders are one network, over any field with a third of a turn w: the entry is that network's, with no phase. -/
theorem order {K : Type} [Field K] [IsCharP K 0] (w : K) (hw : 1 + w + w * w = 0) :
    ∃ o : TwoOrders K, Step.thirdOfATurn o ∧ ¬ Input.order o ∧ o.entry = o.first ∧
      o.entry * o.entry * o.entry ≠ -(o.first * o.first * o.first) := by
  refine ⟨⟨1, w, w, 1⟩, hw, fun h => ?_, rfl, ?_⟩
  · have := h.2; simp only at this; grind
  · simp only; grind

/-- 3d, on the final horizon. The body counts as one pair outside, whatever its ways: Lambda is 67^2 = 4489 times as large. -/
theorem whole : ∃ h : Horizon Rat, Input.light h.sought ∧ Step.sharedCount Step.common ∧ Step.lastPhoton h ∧
    Step.fromTwoDocks k0 Step.common h ∧ Cited.deSitter k0 g0 h ∧ ¬ Input.whole h.start ∧
    g0.G * h.Lambda * (67 * 67 * k0.ln2 * (k0.ex (1 / h.alpha) * k0.ex (1 / h.alpha))) = 4489 * (3 * k0.pi) := by
  refine ⟨⟨1, 1, ⟨1, 1⟩, ⟨67 * 67, 1⟩, 4, 3⟩, rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Step.lastPhoton]; decide +kernel
  · simp only [Step.fromTwoDocks, common_67, k0]; decide +kernel
  · simp only [Cited.deSitter, g0, k0]; decide +kernel
  · simp only [Input.whole]; decide +kernel
  · decide +kernel

/-- The closings as intended, at a relic's weight of one half: 24 bits, two to a placement. -/
def e0 : Closings Rat := ⟨⟨1, 1⟩, 1, 1 / 6, 24, 1 / 2, Cosmology.handedness, 2, 1, 1, List.replicate 12 1, 1 / 4, 1 / 4⟩

theorem handedness_length : Cosmology.handedness.length = 12 := by decide +kernel

theorem e0_holds : Input.once e0.times ∧ Input.light e0.sought ∧ Step.eachPlacement e0 ∧ Step.bitsServe e0 ∧ Step.closing e0 ∧
    Step.allHeat e0 ∧ Step.oneSign e0 ∧ Step.oneEach e0 ∧ Cited.friedmann k0 g0 e0 ∧ Cited.hubbleSphere k0 g0 e0 := by
  refine ⟨rfl, rfl, fun _ => rfl, ⟨?_, ?_, rfl⟩, ?_, rfl, ⟨1, Or.inl rfl, ?_⟩, ?_, ?_, ?_⟩
  · simp only [e0, handedness_length]; decide +kernel
  · decide +kernel
  · simp only [Step.closing, e0]; decide +kernel
  · decide
  · simp only [Step.oneEach, e0, handedness_length]; decide
  · simp only [Cited.friedmann, e0, g0, k0]; decide +kernel
  · simp only [Cited.hubbleSphere, e0, g0, k0]; decide +kernel

/-- 4. The ticks condense again and again, so nothing has to have come by an end: here one closing in all. -/
theorem once : ∃ c : Closings Rat, Input.light c.sought ∧ Step.eachPlacement c ∧ Step.bitsServe c ∧ Cited.hubbleSphere k0 g0 c ∧
    ¬ Input.once c.times ∧ c.bits * c.weight = 1 := by
  refine ⟨{ e0 with times := 2, places := [[0, 1, 2, 3]], H2 := 2, bits := 2 }, rfl, fun h => absurd h (by decide), ⟨?_, ?_, rfl⟩,
    ?_, by simp only [Input.once]; decide, ?_⟩
  · decide +kernel
  · decide +kernel
  · simp only [Cited.hubbleSphere, g0, k0]; decide +kernel
  · decide +kernel

/-! ### Rivals of the steps -/

/-- The lattice taken directly: no running. -/
theorem fields : ∃ r : Running Rat, ¬ Step.fields r ∧ ∃ c, r.meas c ≠ r.run c (r.bit c) :=
  ⟨⟨fun _ => 1, fun _ => 1, fun _ x => 2 * x⟩, fun h => absurd (h 0) (by decide +kernel), 0, by decide +kernel⟩

/-- The cloud cut off at the docks' own momentum. -/
theorem pairCuts : ∃ c : Cloud Rat, Input.whole c.muon ∧ Input.whole c.electron ∧ Step.bodyWays c ∧ Step.massIdentity k0 c ∧
    ¬ Step.pairCuts c ∧ c.ratio ≠ 963 * 963 / (67 * 67) * k0.ex (c.dress c.own) := by
  have e1 : Leptons.networkM.firstPower 11 = 963 := by decide +kernel
  have e2 : Leptons.networkE.firstPower 7 = 67 := by decide +kernel
  refine ⟨⟨⟨963 * 963, 963 * 963⟩, ⟨67 * 67, 67 * 67⟩, 1, 2, 2, fun x => x, 963 * 963 / (67 * 67) * 3⟩, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [Step.bodyWays, e1, e2]; decide +kernel
  · simp only [Step.massIdentity, k0]; decide +kernel
  · simp only [Step.pairCuts]; decide +kernel
  · simp only [k0]; decide +kernel

/-- The mean over the three levels of color: alpha_s = 3 alpha. -/
theorem strand : ∃ c : Couplings Rat, Step.weakPair c ∧ ¬ Step.strand c ∧ 1 / c.color ≠ 2 * c.e2 := by
  refine ⟨⟨.ownPlace, 1, 1 / 2, 1 / 3, 1 / 2 - 3 / 16, 1 / 2 + 3 / 16, 8 / 3, fun _ => 2, fun _ => 2⟩, ?_, ?_, ?_⟩
  · simp only [Step.weakPair]; decide +kernel
  · simp only [Step.strand]; decide +kernel
  · decide +kernel

/-- States of equal weight on one basis alone. -/
theorem filtered : ∃ isState : Sym2 Rat → Prop, ¬ Step.filtered isState ∧
    ∃ p q : Rat, p ≠ 0 ∧ q ≠ 0 ∧ ¬ isState ⟨p * p, 0, q * q⟩ := by
  refine ⟨fun m => m.x = m.z ∧ m.y = 0, fun h => ?_, 1, 2, by decide, by decide, by decide +kernel⟩
  exact absurd ((h ⟨1, 0, 4⟩).mpr ⟨1, 0, 0, 2, by decide +kernel, by simp only [Sym2.mk.injEq]; decide +kernel⟩)
    (by decide +kernel)

/-- Pairs of relics too. -/
theorem mirrors : ∃ v : Inventory, Step.relicHasNoType v ∧ ¬ Step.mirrors v ∧ v.holdsRelic :=
  ⟨⟨fun p => Leptons.Body (Leptons.build p).measuredDocks.length, True, none⟩, rfl,
    fun h => absurd (h.2.mp trivial) (by decide), trivial⟩

/-- Area by the records' spacing, twice the area of one bit. -/
theorem unitOfArea : ∃ g : Geometry Rat, Step.areaLaw g ∧ Cited.unruh k0 g ∧ Cited.jacobson k0 g ∧ ¬ Step.unitOfArea g ∧
    g.G ≠ g.a / (4 * k0.ln2) := by
  refine ⟨⟨1, fun n => 2 * n, 1, fun q => 2 * q, fun s => s, 1 / 2⟩, fun _ => rfl, fun q => ?_, fun q => ?_, fun h => ?_, ?_⟩
  · simp only [k0]; grind
  · simp only [k0]; grind
  · exact absurd (h.1 1) (by decide +kernel)
  · simp only [k0]; decide +kernel

/-- A fixed geometry: no gravity. -/
theorem areaLaw : ∃ g : Geometry Rat, Step.unitOfArea g ∧ Cited.unruh k0 g ∧ Cited.jacobson k0 g ∧ ¬ Step.areaLaw g ∧
    g.G ≠ g.a / (4 * k0.ln2) := by
  refine ⟨⟨1, fun n => n, 1, fun q => 2 * q, fun _ => 0, 0⟩, ⟨fun n => ?_, ?_⟩, fun q => ?_, fun q => ?_, fun h => ?_, ?_⟩
  · grind
  · decide +kernel
  · simp only [k0]; grind
  · simp only [k0]; grind
  · exact absurd (h 1) (by decide +kernel)
  · simp only [k0]; decide +kernel

/-- Every link measurable. -/
theorem measurementBound : ∃ measurable : Nat → Nat → Prop, ¬ Step.measurementBound measurable ∧ measurable 3 3 :=
  ⟨fun _ _ => True, fun h => absurd ((h 3 3 (by decide) (by decide)).mp trivial) (by decide), trivial⟩

/-- The copies counted, as on any other corner. -/
theorem oneState : ∃ c : Corners, Step.corners c ∧ ¬ Step.oneState c ∧ (c.color true 1, c.ways true 1) ≠ (1, 1) := by
  refine ⟨⟨fun g => if g = 1 then 2 else if g = 2 then 1 else 0, fun up g => up && g == 1,
    fun _ g => if g = 1 then 0 else if g = 2 then 1 else 3, fun _ g => if g = 1 then 6 else if g = 2 then 3 else 1⟩,
    ⟨⟨rfl, rfl, rfl⟩, fun up g => ?_, fun up g h => ?_⟩, fun h => absurd (h true 1 rfl).1 (by decide), by decide⟩
  · simp
  · refine ⟨?_, ?_⟩ <;> (by_cases h1 : g = 1 <;> by_cases h2 : g = 2 <;> simp_all)

/-- A turn where no measurement is. -/
theorem ends : ∃ line : List LineStep, (∀ s ∈ line, s.isMeasured = false) ∧ ¬ Step.ends line ∧
    line.foldl (fun u s => if s.turns then !u else u) true ≠ true :=
  ⟨[⟨false, true⟩], by decide, fun h => absurd (h ⟨false, true⟩ (by simp) rfl) (by decide), by decide⟩

/-- A count that belongs to none alone counts for nothing. -/
theorem sharedCount : ∃ count : List Leptons.Network → Nat, ¬ Step.sharedCount count ∧
    count [Leptons.networkE, Leptons.networkM, Leptons.networkT] ≠ 67 :=
  ⟨fun _ => 1, fun h => by
    have a := h [Leptons.networkE, Leptons.networkM, Leptons.networkT]
    rw [common_67] at a; exact absurd a (by decide), by decide⟩

/-- A dressing of another size: opening a closed qubit costs three times what it frees. -/
theorem opens : ∃ c : Couplings Rat, Input.place c ∧ Step.weakPair c ∧ Step.closedQubit k0 c ∧ Step.magnet c ∧ Step.sameCharge c ∧
    ¬ Step.opens c ∧ c.e2 * c.weak ≠ 1 / 2 - 3 * c.e2 / (16 * k0.ln2) := by
  refine ⟨⟨.ownPlace, 1, 1 / 2, 1 / 2, 1 / 2 - 1 / 16, 1 / 2 + 1 / 16, 8, fun _ => 6, fun _ => 2⟩, rfl, ?_, ?_,
    ⟨fun _ => ?_, fun h => ?_⟩, ?_, ?_, ?_⟩
  · simp only [Step.weakPair]; decide +kernel
  · simp only [Step.closedQubit, k0]; decide +kernel
  · decide +kernel
  · exact absurd h (by decide)
  · simp only [Step.sameCharge]; decide +kernel
  · simp only [Step.opens]; decide +kernel
  · simp only [k0]; decide +kernel

/-- The singlet ring counted as no ring, over any field with a third of a turn z: the electron's entry is 8/81 z. -/
theorem ring {K : Type} [Field K] [IsCharP K 0] (z : K) (hz : z ≠ 1 ∧ z * z * z = 1) :
    ∃ r : Ring K, Step.ringCloses r ∧ (∀ a b, a < 3 → b < 3 → (a, b) ≠ (0, 0) → r.weight a b = 1 / 9 ∧ r.phase a b = z ∧
      r.color a b = true) ∧ ¬ Step.ring r z ∧ Step.matrix r 1 1 = 8 / 81 * z ∧ Step.matrix r 1 1 ≠ 8 / 81 * (z + 1 / 8) := by
  have m : Step.matrix (⟨fun a b => if (a, b) = (0, 0) then 0 else 1 / 9, fun a b => if (a, b) = (0, 0) then 1 else z,
      fun a b => !decide ((a, b) = (0, 0)), 1 / 9⟩ : Ring K) 1 1 = 8 / 81 * z := by
    simp [Step.matrix, Step.first, Step.route, List.range, List.range.loop]
    simp only [← Semiring.ofNat_eq_natCast]
    grind
  refine ⟨⟨fun a b => if (a, b) = (0, 0) then 0 else 1 / 9, fun a b => if (a, b) = (0, 0) then 1 else z,
    fun a b => !decide ((a, b) = (0, 0)), 1 / 9⟩, rfl, fun a b _ _ h => ?_, fun h => ?_, m, ?_⟩
  · simp [h]
  · have := h.1 0 0 (by decide) (by decide); simp at this; grind
  · rw [m]; grind

/-- The intended inflation at H = 1, V_0 = 1: V = 1 - j_end/phi^2, with the relic's price as printed. -/
def c0 (j spread : Rat) (terms : List (Rat × Int)) : Inflation Rat :=
  ⟨⟨(Cosmology.pairsOf Cosmology.arm).length, (Cosmology.pairsOf Cosmology.arm).length⟩, 1, 1, fun x => spread * x, terms, fun _ x => 1 / (x * x), j, 1 / (864 * 864 * (864 * 864))⟩

theorem price (j s : Rat) (t : List (Rat × Int)) : Step.relicPrice g0 (c0 j s t) := by
  have e1 : (Cosmology.pairsOf Cosmology.arm).length = 1296 := by decide +kernel
  have e2 : Cosmology.register = 31104 := by decide +kernel
  simp only [Step.relicPrice, e1, e2, c0, g0]; decide +kernel

def J : Rat := 4 * 12 ^ 8

/-- One unit to each of the tick's four amplitudes: the field at a count is twice as large. -/
theorem quantum : ∃ c : Inflation Rat, Input.once c.times ∧ Step.oneSource c ∧ Step.endsAtZero c ∧ ¬ Step.quantum k0 c ∧
    ∃ x, c.energyAt x ≠ c.height * (1 - c.H * c.H / (k0.pi * k0.pi) * c.jend / x) := by
  refine ⟨c0 J 4 [(1, 0), (-(4 * J), -2)], rfl, ?_, fun _ => ?_, fun h => ?_, 1, ?_⟩
  · simp only [Step.oneSource, c0]; decide +kernel
  · decide +kernel
  · exact absurd (h 1) (by decide +kernel)
  · decide +kernel

/-- Another fall between the two values, as the inverse fourth power. -/
theorem oneSource : ∃ c : Inflation Rat, Input.once c.times ∧ Step.quantum k0 c ∧ Step.endsAtZero c ∧ ¬ Step.oneSource c ∧
    ∃ x, c.energyAt x ≠ c.height * (1 - c.H * c.H / (k0.pi * k0.pi) * c.jend / x) := by
  refine ⟨c0 J 1 [(1, 0), (-(J * J), -4)], rfl, fun j => ?_, fun _ => ?_, fun h => ?_, 1, ?_⟩
  · simp only [c0, k0]; grind
  · decide +kernel
  · exact absurd (h (-(J * J), -4) (by simp [c0])) (by decide)
  · decide +kernel

/-- The zero taken on another sphere, of twice the bits. -/
theorem fullRelic : ∃ c : Inflation Rat, Input.whole c.relic ∧ Step.unitOfArea g0 ∧ Step.relicPrice g0 c ∧
    ¬ Step.fullRelic k0 g0 c ∧ c.jend ≠ 4 * k0.pi * 12 ^ 8 := by
  refine ⟨c0 (2 * J) 1 [(1, 0), (-(2 * J), -2)], rfl, g0_holds.1, price _ _ _, fun h => ?_, ?_⟩
  · have q := h.2; simp only [c0, g0, k0] at q; exact absurd q (by decide +kernel)
  · decide +kernel

/-- A relic once for the horizon and not for each placement. -/
theorem closing : ∃ c : Closings Rat, Input.once c.times ∧ Step.eachPlacement c ∧ ¬ Step.closing c ∧
    (c.places.length : Rat) * c.relicsEach ≠ 24 * c.weight := by
  refine ⟨{ e0 with relicsEach := 1 / 12 }, rfl, fun _ => rfl, fun h => ?_, ?_⟩
  · exact absurd h.1 (by decide +kernel)
  · decide +kernel

/-- A start at no stated place: curvature of any size. -/
theorem beganEarly : ∃ before inv : Nat, Step.stretched before inv ∧ ¬ Step.beganEarly before ∧ ¬ 65536 ≤ inv :=
  ⟨0, 1, by simp only [Step.stretched]; decide, by simp only [Step.beganEarly]; decide, by decide⟩

/-- Half of the energy lost before it is heat. -/
theorem allHeat : ∃ c : Closings Rat, Cited.friedmann k0 g0 c ∧ ¬ Step.allHeat c ∧ 8 * k0.pi * g0.G * c.plasma ≠ 3 * c.H2 := by
  refine ⟨{ e0 with plasma := 1 / 8 }, e0_holds.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
  · simp only [Step.allHeat]; decide +kernel
  · decide +kernel

/-- Signs drawn at random: as many of the one as of the other. -/
theorem oneSign : ∃ c : Closings Rat, Input.once c.times ∧ Step.eachPlacement c ∧ Step.closing c ∧ Step.oneEach c ∧
    ¬ Step.oneSign c ∧ (c.signs.foldr (fun t u => t * c.unitsEach + u) 0).natAbs = 0 := by
  refine ⟨{ e0 with signs := [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1] }, rfl, fun _ => rfl, e0_holds.2.2.2.2.1, ?_, ?_, by decide⟩
  · simp only [Step.oneEach, e0, handedness_length]; decide
  · rintro ⟨s, _, h⟩
    have a := h 1 (by simp); have b := h (-1) (by simp)
    omega

end Rival

/-! ## R6. The main theorem -/

/-- What each result needs, and a rival world for each input. -/
theorem main :
    (type_of% @Result.measured ∧ type_of% @Result.muon ∧ type_of% @Result.color ∧ type_of% @Result.born ∧
      type_of% @Result.generations ∧ type_of% @Result.newton ∧ type_of% @Result.newton_by_light ∧ type_of% @Result.entropy ∧
      type_of% @Result.dark ∧ type_of% @Result.coupling_link ∧ type_of% @Result.fine_structure ∧
      type_of% @Result.quark_counts ∧ type_of% @Result.open_order ∧ type_of% @Result.qubit_order ∧
      type_of% @Result.type_kept ∧ type_of% @Result.shared_count ∧ type_of% @Result.weak_angle ∧
      type_of% @Result.neutrino_matrix ∧ type_of% @Result.plateau ∧ type_of% @Result.tilt ∧
      type_of% @Result.zero_of_the_plateau ∧ type_of% @Result.end_of_inflation ∧ type_of% @Result.relics ∧
      type_of% @Result.matter_excess ∧ type_of% @Result.plasma ∧ type_of% @Result.flat ∧
      type_of% @Result.cosmological_constant) ∧
    (type_of% @Rival.light ∧ type_of% @Rival.place ∧ type_of% @Rival.order ∧ type_of% @Rival.whole ∧ type_of% @Rival.once ∧
      type_of% @Rival.fields ∧ type_of% @Rival.pairCuts ∧ type_of% @Rival.strand ∧ type_of% @Rival.filtered ∧
      type_of% @Rival.mirrors ∧ type_of% @Rival.unitOfArea ∧ type_of% @Rival.areaLaw ∧ type_of% @Rival.measurementBound ∧
      type_of% @Rival.oneState ∧ type_of% @Rival.ends ∧ type_of% @Rival.sharedCount ∧ type_of% @Rival.opens ∧
      type_of% @Rival.ring ∧ type_of% @Rival.quantum ∧ type_of% @Rival.oneSource ∧ type_of% @Rival.fullRelic ∧
      type_of% @Rival.closing ∧ type_of% @Rival.beganEarly ∧ type_of% @Rival.allHeat ∧ type_of% @Rival.oneSign) :=
  ⟨⟨@Result.measured, @Result.muon, @Result.color, @Result.born, @Result.generations, @Result.newton,
    @Result.newton_by_light, @Result.entropy, @Result.dark, @Result.coupling_link, @Result.fine_structure,
    @Result.quark_counts, @Result.open_order, @Result.qubit_order, @Result.type_kept, @Result.shared_count,
    @Result.weak_angle, @Result.neutrino_matrix, @Result.plateau, @Result.tilt, @Result.zero_of_the_plateau,
    @Result.end_of_inflation, @Result.relics, @Result.matter_excess, @Result.plasma, @Result.flat,
    @Result.cosmological_constant⟩,
   ⟨@Rival.light, @Rival.place, @Rival.order, @Rival.whole, @Rival.once, @Rival.fields, @Rival.pairCuts, @Rival.strand,
    @Rival.filtered, @Rival.mirrors, @Rival.unitOfArea, @Rival.areaLaw, @Rival.measurementBound, @Rival.oneState, @Rival.ends,
    @Rival.sharedCount, @Rival.opens, @Rival.ring, @Rival.quantum, @Rival.oneSource, @Rival.fullRelic, @Rival.closing,
    @Rival.beganEarly, @Rival.allHeat, @Rival.oneSign⟩⟩

end Inputs

end ChainTheory
