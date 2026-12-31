import ChainTheory.Algebra

/- ChainTheory.Leptons: Part B, the lepton networks: their counts, docks, closure, and generations.
   Checks Secs. S2 (States), S11 (Particles), S13 (Generations), S17 (Mass), and S18 (Charged leptons). -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part B. The leptons -/

/-!
What this part checks: that the definitions of B1, applied to the paper's three lepton networks, give the valence rule, the values 67, 963,
and 3969 of S₁, the ways at one measurement (`firstPower`), with every term computed, the light docks and which count includes its whole
photon cloud; that the pair ket and its projector are unchanged by every change of basis A ⊗ A⁻ᵀ of SL(2,ℂ), whose unitary part is the gauge
transformations, and that the conjugate of a bra end reverses the boosts, the two handednesses of the docks (Lemma "Lorentz group at a qubit
end"); that the space of the measured ends of two docks has spin one half, a rotation by 2π equal to -1, the exchange of the docks as its
matrix β, the Dirac algebra and its traces; that the two docks' values of S₁, as the body's amplitudes, make a state at rest with ū u = u† u
= 2 S₁² (Lemma "The count as a mass"); that on any number of docks a matrix β exists exactly when the number is even, with half the docks of
each handedness (Lemma "Two docks"); that a ququart at a corner meets the condition of Lemma "Coupling at the ends" exactly with three (2,4)
links and, with one dock, is a hub, its free (2,4) link bare or with a leaf; that of the 27 fillings of the core exactly the networks E, M,
and T are bodies (Proposition "Bodies"), each matched to its network by a relabeling of its sites; that with no rule on the docks of a
piece, over all 3375 ordered fillings of the core, a network is measured at two docks and carries one dark doublet, a dock on a dark link,
exactly when its corners are those of E, M, and T (Lemma "One doublet"); that the hubs whose labels one measurement's walk leaves open
(Lemma "The measurement of a body") are those of S₁ on every filling, and that among three rules for a draw only the walk that agrees with
the joint fix gives network M the same S₁ from both docks (Lemma "The measurement of a body"); that the contraction of a ket end with a
bra end is unchanged by every generator and the phase and is the only such pairing, that no pairing of two ket ends survives the phase, and
that the conjugate of a bra end's law is the law of the measured ends at a bra dock (Lemma "Lorentz group at a qubit end"); that at a bra
dock the measured ends' conjugate keeps a phase as a ket end does, that every operator commuting with the rotations, a boost, and the matrix
β is a multiple of the identity, and that a charge opposite at the docks anticommutes with the matrix β (Proposition "Charge"); the rational
constants of the photon cloud; the one-loop constants as averages over the share; and, arithmetic only, the two-loop polarization's rational
bookkeeping.
What rests on the paper: the transcendental steps (the exponential, the polarization integrals and the
measured inputs), which its scripts compute; the log moments of Feynman's parameter, ∫₀¹ x^n ln x dx = −1/(n + 1)²
and ∫₀¹ x^n ln(1 − x) dx = −H_{n+1}/(n + 1), standard integrals that `share_constants` enters as their formulas;
the two-loop coefficients that `twoloop_rationals` enters from a calculation outside this library; statements over the complex numbers,
checked here over the Gaussian rationals; the theorems of the literature it cites (the measurement bound, Feynman's constant, the
spin-statistics theorem, and the exponential map from the generators to SL(2,ℂ)); S₁ at a dock as the body's amplitude there, the count as
the body's mass and the value of the trace pairing the two measurements at the docks, which with the file's pairings pairs a ket end with a
bra end (Lemma "Lorentz group at a qubit end") and whose matrix, with its reverse, is the matrix β, and a body's charge as the unit that
each record of its count carries from one measured dock to the other, all by the paper's one definition (Sec. XI, Particles), with the
spinor's normalization, with which Lemma "The count as a mass" checks the mass; the net number of open ends and its unit; and that the
networks are the leptons, with one unit of this number as their charge in magnitude. The declarations are named for the computation.
-/

namespace Leptons

/-! ## B1. The definitions -/

/-- A network: the dimension of each site, and its links as pairs of sites. A link of type (d, d') is a
pair of qudits of those dimensions in the maximally entangled state on their common support. -/
structure Network where
  dims : List Nat
  links : List (Nat × Nat)
deriving DecidableEq, Repr

namespace Network
def size (w : Network) : Nat := w.dims.length
def dim (w : Network) (i : Nat) : Nat := w.dims.getD i 0
def link (w : Network) (k : Nat) : Nat × Nat := w.links.getD k (0, 0)
def onLink (l : Nat × Nat) (i : Nat) : Bool := l.1 == i || l.2 == i
def other (l : Nat × Nat) (i : Nat) : Nat := if l.1 == i then l.2 else l.1
def degree (w : Network) (i : Nat) : Nat := w.links.countP (fun l => onLink l i)
def nbrs (w : Network) (i : Nat) : List Nat := (w.links.filter (fun l => onLink l i)).map (fun l => other l i)
/-- The links at a site, by index. -/
def linksAt (w : Network) (i : Nat) : List Nat := (List.range w.links.length).filter (fun k => onLink (w.link k) i)
/-- VALENCE: a qudit meets one direction for each pair, so a qudit of dimension d is an end of at most d links. -/
def valenceOk (w : Network) : Bool := (List.range w.size).all (fun i => decide (w.degree i ≤ w.dim i))
/-- The genre of a link, its two end dimensions with the smaller first. -/
def genre (w : Network) (l : Nat × Nat) : Nat × Nat := (min (w.dim l.1) (w.dim l.2), max (w.dim l.1) (w.dim l.2))
/-- The measurement bound: a single measurement fixes a link exactly when d d' ≤ 6, so the measurable types are
(2,2) and (2,3). -/
def measurable (g : Nat × Nat) : Bool := decide (g.1 * g.2 ≤ 6)
/-- A dock is a qubit at the end of exactly one link. -/
def isDock (w : Network) (i : Nat) : Bool := w.dim i == 2 && w.degree i == 1
def dockLink (w : Network) (i : Nat) : Nat := ((w.linksAt i).head?).getD 0
/-- The docks the measurements meet: docks on measurable links. -/
def measuredDocks (w : Network) : List Nat :=
  (List.range w.size).filter (fun i => w.isDock i && measurable (w.genre (w.link (w.dockLink i))))
/-- The measure, the sum of d d' over the links. -/
def measure (w : Network) : Nat := (w.links.map (fun l => w.dim l.1 * w.dim l.2)).foldl (· + ·) 0
/-- The strike, the same sum over the links at the docks the measurements meet. -/
def strike (w : Network) : Nat :=
  (w.measuredDocks.map (fun i => let l := w.link (w.dockLink i); w.dim l.1 * w.dim l.2)).foldl (· + ·) 0

/-- Breadth-first distances from a site (`none` when unreached). -/
def bfs (w : Network) : Nat → List Nat → List (Option Nat) → Nat → List (Option Nat)
  | 0, _, d, _ => d
  | fuel + 1, frontier, d, k =>
    let next := ((frontier.flatMap w.nbrs).filter (fun j => (d.getD j none).isNone)).eraseDups
    if next.isEmpty then d
    else bfs w fuel next (d.mapIdx (fun j v => if next.contains j then some (k + 1) else v)) (k + 1)
def dist (w : Network) (src : Nat) : List (Option Nat) :=
  w.bfs w.size [src] ((List.range w.size).map (fun j => if j == src then some 0 else none)) 0
def distTo (w : Network) (src j : Nat) : Nat := ((w.dist src).getD j none).getD 1000

/-- A hub is a ququart joined to a qutrit, by its (3,4) link. -/
def hubs (w : Network) : List Nat := (List.range w.size).filter (fun i => w.dim i == 4 && (w.nbrs i).any (fun j => w.dim j == 3))
def inlegSite (w : Network) (h : Nat) : Nat := ((w.nbrs h).find? (fun j => w.dim j == 3)).getD 0
/-- THE DRESSING (Lemma "The measurement of a body"): the measurement entered at a dock walks to the hubs nearest it; when it reaches one
hub alone through its (3,4) link, the walk counts that hub's label as fixed, and every other hub's label stays open (a draw between hubs
reached at once leaves both open). The value is the number of hubs whose labels stay open. Lemma "The measurement of a body" fixes the
labels by the body's two measurements together (`jointOpen`), and `dressing_by_count` checks that the two agree on every filling measured at
two docks. -/
def unpassed (w : Network) (entry : Nat) : Nat :=
  let m := (w.hubs.map (w.distTo entry)).foldl min 1000
  let nearest := w.hubs.filter (fun h => w.distTo entry h == m)
  let passed := match nearest with
    | [h] => if w.distTo entry (w.inlegSite h) + 1 == m then 1 else 0
    | _ => 0
  w.hubs.length - passed
/-- S₁, THE WAYS AT ONE MEASUREMENT, taken from a dock: (measure - strike) 3^u. -/
def firstPower (w : Network) (entry : Nat) : Nat := (w.measure - w.strike) * 3 ^ (w.unpassed entry)
/-- The dressing under an alternative rule for a draw: at a draw, the measurement fixes the labels of k of the hubs reached through their
(3,4) links (k = 0 is the walk that agrees with the joint fix, `dressing_by_count`). -/
def unpassedTie (w : Network) (k entry : Nat) : Nat :=
  let m := (w.hubs.map (w.distTo entry)).foldl min 1000
  let nearest := w.hubs.filter (fun h => w.distTo entry h == m)
  let viaIn := nearest.filter (fun h => w.distTo entry (w.inlegSite h) + 1 == m)
  let passed := match nearest with
    | [h] => if w.distTo entry (w.inlegSite h) + 1 == m then 1 else 0
    | _ => min k viaIn.length
  w.hubs.length - passed
def firstPowerTie (w : Network) (k entry : Nat) : Nat := (w.measure - w.strike) * 3 ^ (w.unpassedTie k entry)

/-- PASSAGE: a pair crosses a site from one of its links to another when the two links' supports there, min(d, d') each, meet in at least
two dimensions: s + s' ≥ d + 2. Corollary "Passage" derives it: links compose at a shared qudit as the distillations that make them do, on
their common support: the transport path carries with certainty exactly the directions in which the conjugate of one support meets the
other, s + s' - d of them with readout weight one (Corollary "Weights of placements"). -/
def supp (w : Network) (k : Nat) : Nat := min (w.dim (w.link k).1) (w.dim (w.link k).2)
def passes (w : Network) (k k' s : Nat) : Bool := decide (w.supp k + w.supp k' ≥ w.dim s + 2)
/-- One step of a pair: on link k arriving at site s, it crosses s to a link k' it passes to and runs
to that link's far end. States are (link, arrival site). -/
def stepFrom (w : Network) (st : Nat × Nat) : List (Nat × Nat) :=
  ((w.linksAt st.2).filter (fun k' => k' != st.1 && w.passes st.1 k' st.2)).map (fun k' => (k', other (w.link k') st.2))
def reachAux (w : Network) : Nat → List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | 0, seen, _ => seen
  | fuel + 1, seen, frontier =>
    let next := ((frontier.flatMap w.stepFrom).filter (fun st => !seen.contains st)).eraseDups
    if next.isEmpty then seen else reachAux w fuel (seen ++ next) next
/-- The states a pair reaches from a dock, starting on its link toward the far end. -/
def reachFrom (w : Network) (d : Nat) : List (Nat × Nat) :=
  let k := w.dockLink d
  let start := (k, other (w.link k) d)
  w.reachAux (2 * w.links.length + 1) [start] [start]
/-- A dock is light when it passes a pair into the core, its qutrits. -/
def isLight (w : Network) (d : Nat) : Bool := (w.reachFrom d).any (fun st => w.dim st.2 == 3)
def lightDocks (w : Network) : List Nat := w.measuredDocks.filter w.isLight
/-- Two docks are joined through the network when a walk by passage, each step two links taken alone at one site, leads from one
dock's link to the other's. -/
def joined (w : Network) (d d' : Nat) : Bool := (w.reachFrom d).contains (w.dockLink d', d')
/-- CLOSURE: the count includes the body's whole cloud when two of its light docks pass pairs into one part of it that passage joins, site
by site (Corollary "Whole clouds"). -/
def closed (w : Network) : Bool :=
  w.lightDocks.any (fun d => w.lightDocks.any (fun d' => d != d' && w.joined d d'))
/-- The layers of a measurement's pairs from a dock: the states (link, arrival site) first reached after each step. -/
def layers (w : Network) : Nat → List (Nat × Nat) → List (Nat × Nat) → List (List (Nat × Nat))
  | 0, _, _ => []
  | fuel + 1, seen, frontier =>
    let next := ((frontier.flatMap w.stepFrom).filter (fun st => !seen.contains st)).eraseDups
    frontier :: (if next.isEmpty then [] else layers w fuel (seen ++ next) next)
/-- THE WALK BY PASSAGE, a check on Lemma "The measurement of a body": the measurement's pairs travel from the dock by passage, and a hub
passes no pair; the walk counts as fixed the label of the first hub its pairs reach alone through its (3,4) link, and at a draw none. The
value is the number of hubs whose labels stay open; with `dressing_by_passage`, `dressing_by_count` shows it equals `jointOpen` on every
filling measured at two docks. -/
def passUnpassed (w : Network) (entry : Nat) : Nat :=
  let k := w.dockLink entry
  let start := (k, other (w.link k) entry)
  let ls := w.layers (2 * w.links.length + 1) [start] [start]
  let first := (ls.find? (fun l => l.any (fun st => w.hubs.contains st.2))).getD []
  let arrivals := first.filter (fun st => w.hubs.contains st.2)
  let hit := (arrivals.map (·.2)).eraseDups
  let passed := match hit with
    | [h] => if arrivals.any (fun st => st.2 == h && w.dim (other (w.link st.1) h) == 3) then 1 else 0
    | _ => 0
  w.hubs.length - passed
/-- THE LABELS THE COUNT FIXES (Lemma "The measurement of a body"): the two measurements at a body's docks together fix the label of a hub
whose (3,4) link the pairs of both reach, by passage; no single measurement fixes one. The value is the number of hubs whose labels stay
open. -/
def jointOpen (w : Network) : Nat :=
  w.hubs.length - (w.hubs.filter (fun h => w.measuredDocks.all (fun d =>
    (w.reachFrom d).any (fun st => st.2 == h && w.dim (other (w.link st.1) h) == 3)))).length
/-- The free slots off the docks: sites other than docks that are an end of fewer links than their dimension. -/
def freeOffDocks (w : Network) : List Nat :=
  (List.range w.size).filter (fun i => !w.isDock i && decide (w.degree i < w.dim i))
/-- A line attached at a site, ending there in a qudit of dimension d. -/
def attach (w : Network) (i d : Nat) : Network := ⟨w.dims ++ [d], w.links ++ [(i, w.size)]⟩
/-- A free slot passes a pair when a pair arriving on a line attached there, ending in a qubit or a qutrit as the ends of a photon's row do,
crosses the slot's site onto one of its links by the passage rule. -/
def slotPasses (w : Network) (i : Nat) : Bool :=
  [2, 3].any (fun d => let w' := w.attach i d
    (w'.linksAt i).any (fun k' => k' != w.links.length && w'.passes w.links.length k' i))
/-- THE CONDITION OF LEMMA "Coupling at the ends": the free slots off the docks pass no pair. -/
def lemma1Condition (w : Network) : Bool := w.freeOffDocks.all (fun i => !w.slotPasses i)
/-- The docks of a network: its qubits at the end of one link. -/
def dockCount (w : Network) : Nat := (List.range w.size).countP w.isDock

end Network

/-! ## B1.1 The space of the measured ends -/

/-- The Pauli matrices and the identity on a qubit. -/
def I2 : Mat GI := Mat.idG 2
def sX : Mat GI := [[GI.zero, GI.one], [GI.one, GI.zero]]
def sY : Mat GI := [[GI.zero, GI.neg GI.I], [GI.I, GI.zero]]
def sZ : Mat GI := [[GI.one, GI.zero], [GI.zero, GI.neg GI.one]]
def sig : Nat → Mat GI | 0 => sX | 1 => sY | _ => sZ
/-- The space of the measured ends of two docks, C^2_dock ⊗ C^2_spin. Each dock qubit carries the Lorentz algebra at a qubit end (Lemma
"Lorentz group at a qubit end", `pair_lorentz`), with rotations σ_k/2 and boosts (i/2)σ_k at a ket dock and -(i/2)σ_k at a bra dock, which
takes the conjugate of a bra end (`join_pairing`). Doubled, the rotations of this space are 2J_k = 1 ⊗ σ_k, and the boosts with opposite
signs at the two docks are 2K_k = Z ⊗ iσ_k. -/
def twoJ (k : Nat) : Mat GI := Mat.kronG I2 (sig k)
def twoK (k : Nat) : Mat GI := Mat.kronG sZ (Mat.scaleG GI.I (sig k))
/-- The matrix β: the exchange of the two docks. -/
def beta : Mat GI := Mat.kronG sX I2
/-- The rotation by π about the third axis, exp(-iπ J_3) = cos(π/2) - i sin(π/2) σ_3 on the spin factor,
since σ_3² = 1. -/
def rotPi : Mat GI := Mat.scaleG (GI.neg GI.I) (twoJ 2)
/-- The docks' matrices, Dirac's algebra. -/
def gam : Nat → Mat GI
  | 0 => beta
  | k + 1 => Mat.kronG (Mat.scaleG GI.I sY) (sig k)
def gam5 : Mat GI := Mat.scaleG (GI.neg GI.one) (Mat.kronG sZ I2)
def eta (μ : Nat) : Int := if μ = 0 then 1 else -1
/-- The Levi-Civita symbol, and the sum over the three axes. -/
def eps (i j k : Nat) : Int :=
  if (i, j, k) = (0, 1, 2) ∨ (i, j, k) = (1, 2, 0) ∨ (i, j, k) = (2, 0, 1) then 1
  else if (i, j, k) = (0, 2, 1) ∨ (i, j, k) = (2, 1, 0) ∨ (i, j, k) = (1, 0, 2) then -1 else 0
def sumOver (f : Nat → Mat GI) : Mat GI := [0, 1, 2].foldl (fun acc k => Mat.addG acc (f k)) (Mat.zeroG 4)


/-- A matrix β on n docks is A ⊗ 1, since it commutes with the rotations; with boost signs s_i it must anticommute with the boosts, (s_i +
s_j) A_ij = 0 for all i, j, and square to one. Over the Gaussian rationals, A = B/m with B Gaussian-integral and m ≠ 0, so B² = m² 1. -/
def anticomm {n : Nat} (s : Fin n → Int) (B : Fin n → Fin n → GI) : Prop :=
  ∀ i j, GI.smul (s i + s j) (B i j) = GI.zero
def sq2 (B : Fin 2 → Fin 2 → GI) (i j : Fin 2) : GI := GI.add (GI.mul (B i 0) (B 0 j)) (GI.mul (B i 1) (B 1 j))
def scalar (m : Int) {n : Nat} (i j : Fin n) : GI := if i = j then ⟨m * m, 0⟩ else GI.zero
/-- The sum of f 0, ..., f (n - 1). -/
def sumTo (f : Nat → GI) : Nat → GI
  | 0 => GI.zero
  | k + 1 => GI.add (sumTo f k) (f k)
/-- The square of a matrix on n docks. -/
def sqN {n : Nat} (B : Fin n → Fin n → GI) (i j : Fin n) : GI :=
  sumTo (fun k => if h : k < n then GI.mul (B i ⟨k, h⟩) (B ⟨k, h⟩ j) else GI.zero) n
/-- A matrix β on n docks: boost signs s_i = ±1 and a matrix A ⊗ 1 that anticommutes with the boosts and squares to one, with A = B/m. -/
def RestLetter (n : Nat) : Prop :=
  ∃ (s : Fin n → Int) (B : Fin n → Fin n → GI) (m : Int),
    (∀ i, s i = 1 ∨ s i = -1) ∧ m ≠ 0 ∧ anticomm s B ∧ ∀ i j, sqN B i j = scalar m i j
/-- A body: a network measured at one dock at least, so that it has measured ends, whose space has a matrix β. -/
def Body (n : Nat) : Prop := 0 < n ∧ RestLetter n

/-! ## B1.2 The three networks -/

/-- The three networks of the paper's figure of the networks, with their sites in the order E (A, B, C, H, a1, a2, a3, w1, w2), M (A, B, C,
H, H2, a1, a2, a3, b1, b2, b3, w1, w2) and T (A, B, C, H, H2, H3, a1, a2, a3, b1, b2, b3, c1, c2, c3, w1, w2): the core A, B, C; the hubs H,
H2, H3 at A, B, C; the qubits a, b, c on the (2,4) links of each hub, the first two paired; and the docks w1, w2. -/
def networkE : Network := ⟨[3, 3, 3, 4, 2, 2, 2, 2, 2],
  [(0, 1), (1, 2), (0, 2), (3, 0), (3, 4), (3, 5), (3, 6), (4, 5), (1, 7), (2, 8)]⟩
def networkM : Network := ⟨[3, 3, 3, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2],
  [(0, 1), (1, 2), (0, 2), (3, 0), (3, 5), (3, 6), (3, 7), (5, 6), (4, 1), (4, 8), (4, 9), (4, 10), (8, 9),
   (12, 2), (11, 10)]⟩
def networkT : Network := ⟨[3, 3, 3, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2],
  [(0, 1), (1, 2), (0, 2), (3, 0), (3, 6), (3, 7), (3, 8), (6, 7), (4, 1), (4, 9), (4, 10), (4, 11), (9, 10),
   (5, 2), (5, 12), (5, 13), (5, 14), (12, 13), (15, 11), (16, 14)]⟩

/-! ## B1.3 The networks on the core (Proposition "Bodies") -/

/-- What a corner of the core has: a (2,3) dock, a hub with its free (2,4) link bare, or a hub whose free (2,4) link has a (2,2) leaf. -/
inductive Piece where
  | dock | hub | hubLeaf
deriving DecidableEq, Repr

/-- The core, three qutrits joined pairwise, with each corner filled by a piece. A hub is a ququart joined to the corner by its (3,4) link
and to three qubits by (2,4) links, the first two paired by a (2,2) link; the leaf is a qubit joined to the third (2,4) link by a (2,2)
link. -/
def addPiece (w : Network) (c : Nat) : Piece → Network
  | .dock => ⟨w.dims ++ [2], w.links ++ [(c, w.size)]⟩
  | .hub => let h := w.size
      ⟨w.dims ++ [4, 2, 2, 2], w.links ++ [(c, h), (h, h + 1), (h, h + 2), (h, h + 3), (h + 1, h + 2)]⟩
  | .hubLeaf => let h := w.size
      ⟨w.dims ++ [4, 2, 2, 2, 2], w.links ++ [(c, h), (h, h + 1), (h, h + 2), (h, h + 3), (h + 1, h + 2), (h + 3, h + 4)]⟩
def core : Network := ⟨[3, 3, 3], [(0, 1), (1, 2), (0, 2)]⟩
def build (p : Piece × Piece × Piece) : Network :=
  addPiece (addPiece (addPiece core 0 p.1) 1 p.2.1) 2 p.2.2
def pieces : List Piece := [.dock, .hub, .hubLeaf]
def fillings : List (Piece × Piece × Piece) :=
  pieces.flatMap (fun a => pieces.flatMap (fun b => pieces.map (fun c => (a, b, c))))
def hubCount (p : Piece × Piece × Piece) : Nat := [p.1, p.2.1, p.2.2].countP (· != .dock)
def leafCount (p : Piece × Piece × Piece) : Nat := [p.1, p.2.1, p.2.2].countP (· == .hubLeaf)
/-- Relabel the sites of a network by a list `perm` (site i goes to perm[i]); links compared as sets. -/
def relabel (perm : List Nat) (w : Network) : List (Nat × Nat) :=
  w.links.map (fun l => (min (perm.getD l.1 0) (perm.getD l.2 0), max (perm.getD l.1 0) (perm.getD l.2 0)))
def sameLinks (a b : List (Nat × Nat)) : Bool :=
  a.length == b.length && a.all (fun l => b.contains l) && b.all (fun l => a.contains l)
def normLinks (w : Network) : List (Nat × Nat) := w.links.map (fun l => (min l.1 l.2, max l.1 l.2))
def dimsAgree (perm : List Nat) (a b : Network) : Bool :=
  a.size == b.size && (List.range a.size).all (fun i => a.dim i == b.dim (perm.getD i 0))
/-- The network of each generation. -/
def generation : Nat → Network
  | 1 => networkE
  | 2 => networkM
  | _ => networkT
def isPerm (perm : List Nat) : Bool := (List.range perm.length).all (fun j => perm.contains j)
def noDup (l : List (Nat × Nat)) : Bool := l.all (fun x => l.count x == 1)
/-- `perm` carries network a onto network b: a bijection of the sites that keeps every dimension and every link. -/
def relabels (perm : List Nat) (a b : Network) : Bool :=
  perm.length == a.size && isPerm perm && dimsAgree perm a b && noDup (normLinks b) &&
    noDup (relabel perm a) && sameLinks (relabel perm a) (normLinks b)

/-- A corner may also be left empty, so that its qutrit keeps a free slot. -/
def addCorner (w : Network) (c : Nat) : Option Piece → Network
  | none => w
  | some p => addPiece w c p
def buildAny (p : Option Piece × Option Piece × Option Piece) : Network :=
  addCorner (addCorner (addCorner core 0 p.1) 1 p.2.1) 2 p.2.2
def cornerOptions : List (Option Piece) := [none, some .dock, some .hub, some .hubLeaf]
def allFillings : List (Option Piece × Option Piece × Option Piece) :=
  cornerOptions.flatMap (fun a => cornerOptions.flatMap (fun b => cornerOptions.map (fun c => (a, b, c))))
def isFilled (p : Option Piece × Option Piece × Option Piece) : Bool := p.1.isSome && p.2.1.isSome && p.2.2.isSome

/-! ## B1.4 The corner pieces (Proposition "Bodies") -/

/-- What lies beyond a (2,4) link of a ququart at a corner, up to intermediate qubits: nothing, so that the link is dark and its qubit a
bare dock; a (2,2) leaf; or a (2,2) link to the qubit of the (2,4) link it names. -/
inductive Beyond where
  | bare | leaf | pair (j : Nat)
deriving DecidableEq, Repr

def Beyond.isPair : Beyond → Bool
  | .pair _ => true
  | _ => false

/-- A ququart joined to corner 0 by its (3,4) link, with a (2,4) link to a qubit for each entry of `legs` and beyond each (2,4) link what
its entry says, a pair laid once, from the lower (2,4) link; the other two corners have (2,3) docks. -/
def ququartPiece (legs : List Beyond) : Network :=
  let base : Network := ⟨[3, 3, 3, 4] ++ legs.map (fun _ => 2),
    [(0, 1), (1, 2), (0, 2), (0, 3)] ++ (List.range legs.length).map (fun i => (3, 4 + i))⟩
  let w := (List.range legs.length).foldl (fun (w : Network) i => match legs.getD i .bare with
      | .leaf => ⟨w.dims ++ [2], w.links ++ [(4 + i, w.size)]⟩
      | .pair j => if i < j then ⟨w.dims, w.links ++ [(4 + i, 4 + j)]⟩ else w
      | .bare => w) base
  ⟨w.dims ++ [2, 2], w.links ++ [(1, w.size), (2, w.size + 1)]⟩
/-- Every pattern of at most three (2,4) links, each bare, with a leaf, or paired with another. -/
def beyondChoices : List Beyond := [.bare, .leaf, .pair 0, .pair 1, .pair 2]
def legPatterns : List (List Beyond) :=
  [[]] ++ beyondChoices.map (fun a => [a]) ++
  beyondChoices.flatMap (fun a => beyondChoices.map (fun b => [a, b])) ++
  beyondChoices.flatMap (fun a => beyondChoices.flatMap (fun b => beyondChoices.map (fun c => [a, b, c])))
/-- A pattern is consistent when each pair names another (2,4) link that names it back. -/
def consistent (legs : List Beyond) : Bool :=
  (List.range legs.length).all (fun i => match legs.getD i .bare with
    | .pair j => decide (j < legs.length) && j != i && legs.getD j .bare == .pair i
    | _ => true)
/-- The six orders of the three (2,4) links, sites 4, 5, and 6, as relabelings that fix every other site. -/
def legOrders : List (List Nat) := [[4, 5, 6], [4, 6, 5], [5, 4, 6], [5, 6, 4], [6, 4, 5], [6, 5, 4]]
def legRelabel (σ : List Nat) (n : Nat) : List Nat := [0, 1, 2, 3] ++ σ ++ (List.range (n - 7)).map (· + 7)
/-- THE DARK DOUBLETS (Lemma "One doublet"): the docks of a network on dark links, which no measurement meets. -/
def Network.doublets (w : Network) : Nat :=
  (List.range w.size).countP (fun i => w.isDock i && !measurable (w.genre (w.link (w.dockLink i))))
/-- A corner with a (2,3) dock (none) or a ququart joined to it by its (3,4) link, with the (2,4) links of a pattern. -/
def addCorner3 (w : Network) (c : Nat) : Option (List Beyond) → Network
  | none => ⟨w.dims ++ [2], w.links ++ [(c, w.size)]⟩
  | some legs =>
    let h := w.size
    let base : Network := ⟨w.dims ++ [4] ++ legs.map (fun _ => 2),
      w.links ++ [(c, h)] ++ (List.range legs.length).map (fun i => (h, h + 1 + i))⟩
    (List.range legs.length).foldl (fun (v : Network) i => match legs.getD i .bare with
      | .leaf => ⟨v.dims ++ [2], v.links ++ [(h + 1 + i, v.size)]⟩
      | .pair j => if i < j then ⟨v.dims, v.links ++ [(h + 1 + i, h + 1 + j)]⟩ else v
      | .bare => v) base
/-- Every way to fill a corner with no rule on its docks: a (2,3) dock, or a ququart with three (2,4) links, each bare, with a leaf, or
paired, the (2,4) links Lemma "Coupling at the ends" requires. -/
def cornerChoices : List (Option (List Beyond)) :=
  [none] ++ (legPatterns.filter (fun legs => consistent legs && legs.length == 3)).map some
def buildCorners (a b c : Option (List Beyond)) : Network := addCorner3 (addCorner3 (addCorner3 core 0 a) 1 b) 2 c
/-- The kind of a corner: 0 a dock, 1 a hub (two (2,4) links paired, one bare), 2 a hub with a leaf (two paired, one with a leaf), 3 any
other ququart. -/
def cornerKind : Option (List Beyond) → Nat
  | none => 0
  | some legs => if legs.countP Beyond.isPair == 2 then (if legs.contains .leaf then 2 else 1) else 3
/-- The corner of a piece. -/
def pieceCorner : Piece → Option (List Beyond)
  | .dock => none
  | .hub => some [.pair 1, .pair 0, .bare]
  | .hubLeaf => some [.pair 1, .pair 0, .leaf]


/-! ## B2. S₁, the ways at one measurement -/

/-- The valence rule holds at every site of the three networks. -/
theorem valence : networkE.valenceOk = true ∧ networkM.valenceOk = true ∧ networkT.valenceOk = true := by
  decide +kernel

/-- Each network is measured at two docks, w1 and w2 (sites 7, 8 of E; 11, 12 of M; 15, 16 of T). -/
theorem measured_docks : networkE.measuredDocks = [7, 8] ∧ networkM.measuredDocks = [11, 12] ∧ networkT.measuredDocks = [15, 16] := by
  decide +kernel

/-- The measure, the strike and the hubs whose labels stay open, from either dock. -/
theorem terms :
    (networkE.measure, networkE.strike, networkE.unpassed 7, networkE.unpassed 8) = (79, 12, 0, 0) ∧
    (networkM.measure, networkM.strike, networkM.unpassed 11, networkM.unpassed 12) = (117, 10, 2, 2) ∧
    (networkT.measure, networkT.strike, networkT.unpassed 15, networkT.unpassed 16) = (155, 8, 3, 3) := by
  decide +kernel

/-- S₁, the same from either dock. -/
theorem first_powers :
    networkE.firstPower 7 = 67 ∧ networkE.firstPower 8 = 67 ∧ networkM.firstPower 11 = 963 ∧ networkM.firstPower 12 = 963 ∧
    networkT.firstPower 15 = 3969 ∧ networkT.firstPower 16 = 3969 := by
  decide +kernel

/-- The leading order, the mass as the count, S₁², m_mu/m_e = (963/67)^2 and m_tau/m_e = (3969/67)^2, and the ratio of the tau to the muon,
(3969/963)^2 = (441/107)^2. -/
theorem leading_order :
    networkM.firstPower 11 ^ 2 = 927369 ∧ networkE.firstPower 7 ^ 2 = 4489 ∧ networkT.firstPower 15 ^ 2 = 15752961 ∧
    qeq ((networkT.firstPower 15 : Int) ^ 2, (networkM.firstPower 11 : Int) ^ 2) (441 ^ 2, 107 ^ 2) = true := by
  decide +kernel

/-- Koide's ratio at leading order, Q = Σ m / (Σ √m)^2 with √m proportional to S₁: 16684819/24990001 = 2/3 + 74455/74970003. -/
theorem koide_leading_order :
    let s := (networkE.firstPower 7 : Int) + networkM.firstPower 11 + networkT.firstPower 15
    let q := (networkE.firstPower 7 : Int) ^ 2 + (networkM.firstPower 11 : Int) ^ 2 + (networkT.firstPower 15 : Int) ^ 2
    (q, s ^ 2) = (16684819, 24990001) ∧ qeq (qadd (q, s ^ 2) (-2, 3)) (74455, 74970003) = true := by
  decide +kernel

/-! ## B3. Which counts include a whole cloud -/

/-- The hub (Lemma "The pieces"): at a ququart, no two of its links pass a pair (the (3,4) link's support three and a (2,4) link's support
two meet in one dimension, two (2,4) links in at most one). -/
theorem hub_passes_no_pair :
    [networkE, networkM, networkT].all (fun w => w.hubs.all (fun h => (w.linksAt h).all (fun k =>
      (w.linksAt h).all (fun k' => k == k' || !w.passes k k' h)))) = true := by
  decide +kernel

/-- The light docks: both docks of E, the dock w2 of M, and none of T. -/
theorem light_docks : networkE.lightDocks = [7, 8] ∧ networkM.lightDocks = [12] ∧ networkT.lightDocks = [] := by
  decide +kernel

/-- Corollary "Whole clouds": the count includes the whole cloud on E and on neither M nor T. -/
theorem closure : networkE.closed = true ∧ networkM.closed = false ∧ networkT.closed = false := by
  decide +kernel

/-- The cut's placement (Table "Every step"): of E, M, and T, exactly one body has a light dock and does not include its whole cloud,
network M, at whose measured mass the paper cuts the cloud of every such body. -/
theorem cut_placement :
    [networkE, networkM, networkT].map (fun w => !w.closed && !w.lightDocks.isEmpty) = [false, true, false] := by
  decide +kernel

/-! ## B4. The Lorentz group at a qubit end (Lemma "Lorentz group at a qubit end") -/

/-- Transpose, conjugate, and adjoint of a matrix with Gaussian-integer entries. -/
def transposeM (m : Mat GI) : Mat GI := Mat.tabulate (m.getD 0 []).length m.length (fun i j => Mat.get GI.zero m j i)
def conjG (a : GI) : GI := ⟨a.re, -a.im⟩
def adjointM (m : Mat GI) : Mat GI := (transposeM m).map (·.map conjG)
/-- The pair ket of a qubit pair, √2 |ω₂⟩ = |00⟩ + |11⟩, as a column, and its projector, 2P₂. -/
def omega2 : Mat GI := [[GI.one], [GI.zero], [GI.zero], [GI.one]]
def proj2 : Mat GI := Mat.mulG omega2 (adjointM omega2)
def zeroCol : Mat GI := [[GI.zero], [GI.zero], [GI.zero], [GI.zero]]
/-- The six real generators of SL(2,ℂ) at a qubit, doubled: iσ_k, whose exponentials are the unitary changes of basis (the gauge
transformations), and σ_k, whose exponentials are the Hermitian ones. -/
def slGen : Nat → Mat GI
  | 0 => Mat.scaleG GI.I sX
  | 1 => Mat.scaleG GI.I sY
  | 2 => Mat.scaleG GI.I sZ
  | 3 => sX
  | 4 => sY
  | _ => sZ
/-- A change of basis A at one end of a pair, with A⁻ᵀ at the other; for A = exp(tX) its generator is
X ⊗ 1 - 1 ⊗ Xᵀ. -/
def onPair (X : Mat GI) : Mat GI := Mat.subG (Mat.kronG X I2) (Mat.kronG I2 (transposeM X))
/-- The law of the measured ends at a bra dock, A⁻†, the conjugate of the bra end's A⁻ᵀ (`join_pairing`), has the generator -X†. -/
def atBra (X : Mat GI) : Mat GI := Mat.scaleG (GI.neg GI.one) (adjointM X)

/-- LEMMA "Lorentz group at a qubit end". Every generator of SL(2,ℂ), taken as A ⊗ A⁻ᵀ, annihilates the pair ket and commutes with the pair
projector, so the pair ket, its projector and every trace built from them are unchanged by every invertible change of basis, not only by the
unitary ones. At a ket end the change of basis is A; at a bra dock, which takes the conjugate of a bra end, it is A⁻† (`join_pairing`),
which keeps each rotation iσ_k and reverses each boost σ_k, so the two docks carry the two handednesses. -/
theorem pair_lorentz :
    (List.range 6).all (fun a => Mat.mulG (onPair (slGen a)) omega2 == zeroCol) = true ∧
    (List.range 6).all (fun a => Mat.comm (onPair (slGen a)) proj2 == Mat.zeroG 4) = true ∧
    [0, 1, 2].all (fun k => atBra (slGen k) == slGen k && atBra (slGen (k + 3)) == Mat.scaleG (GI.neg GI.one) (slGen (k + 3))) = true := by
  decide +kernel

/-! ## B4.1 Spin (Proposition "Spin") -/

/-- The rotations and the boosts of the measured ends make the Lorentz algebra: with the doubled generators, [2J_i, 2J_j] = 2i ε 2J_k,
[2J_i, 2K_j] = 2i ε 2K_k, [2K_i, 2K_j] = -2i ε 2J_k. -/
theorem lorentz_algebra :
    [0, 1, 2].all (fun i => [0, 1, 2].all (fun j =>
      Mat.comm (twoJ i) (twoJ j) == sumOver (fun k => Mat.scaleG ⟨0, 2 * eps i j k⟩ (twoJ k)) &&
      Mat.comm (twoJ i) (twoK j) == sumOver (fun k => Mat.scaleG ⟨0, 2 * eps i j k⟩ (twoK k)) &&
      Mat.comm (twoK i) (twoK j) == sumOver (fun k => Mat.scaleG ⟨0, -2 * eps i j k⟩ (twoJ k)))) = true := by
  decide +kernel

/-- J² = 3/4: the doubled rotations square to three. -/
theorem spin_half : sumOver (fun k => Mat.mulG (twoJ k) (twoJ k)) = Mat.scaleG (GI.ofInt 3) (Mat.idG 4) := by
  decide +kernel

/-- A rotation by 2π is -1: the rotation by π squares to -1, and σ_3² = 1, which gives the rotation its
closed form. -/
theorem rotation_by_two_pi :
    Mat.mulG (sig 2) (sig 2) = I2 ∧ Mat.mulG rotPi rotPi = Mat.scaleG (GI.neg GI.one) (Mat.idG 4) := by
  decide +kernel

/-- The matrix β, the exchange of the docks, squares to one, commutes with the rotations, anticommutes with every boost, and has a
two-dimensional +1 eigenspace (tr(1 + β)/2 = 2), the rest states, one spin doublet. -/
theorem rest_letter :
    Mat.mulG beta beta = Mat.idG 4 ∧
    [0, 1, 2].all (fun k => Mat.comm beta (twoJ k) == Mat.zeroG 4 && Mat.acomm beta (twoK k) == Mat.zeroG 4) = true ∧
    Mat.traceG (Mat.addG (Mat.idG 4) beta) = GI.ofInt 4 := by
  decide +kernel

/-- THE MATRIX β AS THE MASS TERM (Proposition "Spin"). On the space ψ = (χ, η̄) of the measured ends of two docks, indexed 2·dock + spin,
the count's pairing with its reverse, χᵀη and its conjugate, is χ†η̄ + η̄†χ, whose matrix joins each spin component at one dock with the
same component at the other: `massTermM`. -/
def massTermM : Mat GI :=
  Mat.tabulate 4 4 (fun i j => if i / 2 != j / 2 && i % 2 == j % 2 then GI.one else GI.zero)

/-- A matrix on two docks with dock part [[0, 9], [1, 0]], three times [[0, 3], [1/3, 0]]. -/
def unequalB : Mat GI := Mat.kronG [[GI.zero, GI.ofInt 9], [GI.one, GI.zero]] I2

/-- PROPOSITION "Spin", the matrix β as the mass term: the matrix of the count's pairing with its reverse is `beta`, which is Hermitian.
Without Hermiticity the conditions of commuting with the rotations, anticommuting with every boost, and squaring to a multiple of one admit
`unequalB`, under which the unequal amplitudes 963 and 321 make a state at rest; it is not Hermitian, so the mass term excludes it. -/
theorem rest_letter_as_mass_term :
    massTermM = beta ∧ adjointM beta = beta ∧
    Mat.mulG unequalB unequalB = Mat.scaleG (GI.ofInt 9) (Mat.idG 4) ∧
    [0, 1, 2].all (fun k => Mat.comm unequalB (twoJ k) == Mat.zeroG 4 &&
      Mat.acomm unequalB (twoK k) == Mat.zeroG 4) = true ∧
    adjointM unequalB ≠ unequalB ∧
    Mat.mulG unequalB [[GI.ofInt 963], [GI.zero], [GI.ofInt 321], [GI.zero]] =
      Mat.scaleG (GI.ofInt 3) [[GI.ofInt 963], [GI.zero], [GI.ofInt 321], [GI.zero]] := by
  decide +kernel

/-- The docks' matrices carry the Dirac algebra: {γ^μ, γ^ν} = 2η^{μν}, γ^5 = iγ^0γ^1γ^2γ^3, and the contractions γ^μ γ_μ = 4 and γ^μ γ^ν γ_μ
= -2γ^ν, which give the on-shell numerator of the self-energy, 4 - 2(1 - x)γ^0, equal to 2(1 + x) on the rest states, where γ^0 = β = 1. -/
theorem dirac_algebra :
    [0, 1, 2, 3].all (fun μ => [0, 1, 2, 3].all (fun ν =>
      Mat.acomm (gam μ) (gam ν) == (if μ = ν then Mat.scaleG (GI.ofInt (2 * eta μ)) (Mat.idG 4) else Mat.zeroG 4))) = true ∧
    gam5 = Mat.scaleG GI.I (Mat.mulG (Mat.mulG (Mat.mulG (gam 0) (gam 1)) (gam 2)) (gam 3)) ∧
    [0, 1, 2, 3].foldl (fun acc μ => Mat.addG acc (Mat.scaleG (GI.ofInt (eta μ)) (Mat.mulG (gam μ) (gam μ)))) (Mat.zeroG 4)
      = Mat.scaleG (GI.ofInt 4) (Mat.idG 4) ∧
    [0, 1, 2, 3].all (fun ν => [0, 1, 2, 3].foldl (fun acc μ =>
      Mat.addG acc (Mat.scaleG (GI.ofInt (eta μ)) (Mat.mulG (Mat.mulG (gam μ) (gam ν)) (gam μ)))) (Mat.zeroG 4)
        == Mat.scaleG (GI.ofInt (-2)) (gam ν)) = true := by
  decide +kernel

/-- The metric, diag(1, -1, -1, -1). -/
def metric (μ ν : Nat) : Int := if μ = ν then eta μ else 0
def prod4 (a b c d : Nat) : Mat GI := Mat.mulG (Mat.mulG (Mat.mulG (gam a) (gam b)) (gam c)) (gam d)
def idx : List Nat := [0, 1, 2, 3]

/-- The Dirac traces on the docks: tr γ^μ = 0, tr γ^μγ^ν = 4η^{μν}, the trace of three γ's vanishes, and tr γ^μγ^αγ^νγ^β = 4(η^{μα}η^{νβ} -
η^{μν}η^{αβ} + η^{μβ}η^{να}). By linearity these give every trace of the self-energy and of the polarization loop, whose transverse part is
-8x(1 - x). -/
theorem dirac_traces :
    idx.all (fun μ => Mat.traceG (gam μ) == GI.zero) = true ∧
    idx.all (fun μ => idx.all (fun ν => Mat.traceG (Mat.mulG (gam μ) (gam ν)) == GI.ofInt (4 * metric μ ν))) = true ∧
    idx.all (fun μ => idx.all (fun ν => idx.all (fun ρ =>
      Mat.traceG (Mat.mulG (Mat.mulG (gam μ) (gam ν)) (gam ρ)) == GI.zero))) = true ∧
    idx.all (fun μ => idx.all (fun α => idx.all (fun ν => idx.all (fun β =>
      Mat.traceG (prod4 μ α ν β) == GI.ofInt (4 * (metric μ α * metric ν β - metric μ ν * metric α β +
        metric μ β * metric ν α)))))) = true := by
  decide +kernel

/-- A body at rest on the measured ends of two docks, with amplitude a₁ at dock 1 and a₂ at dock 2, spin up, as a column. -/
def restSpinor (a1 a2 : Int) : Mat GI := Mat.kronG [[GI.ofInt a1], [GI.ofInt a2]] [[GI.one], [GI.zero]]
/-- ū u = u† β u and u† u of a column. -/
def ubarU (u : Mat GI) : Mat GI := Mat.mulG (adjointM u) (Mat.mulG beta u)
def udagU (u : Mat GI) : Mat GI := Mat.mulG (adjointM u) u
/-- THE COUNT AS A MASS (Lemma "The count as a mass"): with the values of S₁ from the two docks as the body's amplitudes there, the body is
at rest (β u = u), and ū u = u† u = 2 S₁², so that in the normalization ū γ^μ u = 2 p^μ its mass is S₁², the count. -/
def restMassOk (w : Network) : Bool :=
  match w.measuredDocks.map w.firstPower with
  | [a1, a2] =>
    let u := restSpinor a1 a2
    Mat.mulG beta u == u && ubarU u == [[GI.ofInt (2 * (a1 : Int) * a1)]] && udagU u == [[GI.ofInt (2 * (a1 : Int) * a1)]]
  | _ => false

/-- THE COUNT AS A MASS (Lemma "The count as a mass"). On networks E, M, and T the two docks' values of S₁ make a rest state whose ū u and
u† u are twice the count; and on the measured ends of two docks a state with amplitudes a₁, a₂ (here 0 to 3) is at rest exactly when a₁ =
a₂. -/
theorem rest_mass :
    [networkE, networkM, networkT].all restMassOk = true ∧
    (List.range 4).all (fun i => (List.range 4).all (fun j =>
      (Mat.mulG beta (restSpinor i j) == restSpinor i j) == (i == j))) = true := by
  decide +kernel

/-- The order sign at a qubit: two measurements in different bases anticommute, XZ = -ZX, the sign that a closed loop of the body records
once. -/
theorem order_sign : Mat.mulG sX sZ = Mat.scaleG (GI.neg GI.one) (Mat.mulG sZ sX) := by
  decide +kernel

theorem sq_ne_zero (m : Int) (hm : m ≠ 0) : m * m ≠ 0 := by
  intro h; rcases Int.mul_eq_zero.mp h with h | h <;> exact hm h

/-- An entry that a boost sign pair of equal signs multiplies by ±2 vanishes. -/
theorem zero_of_equal_signs (c d : Int) (hc : c = 1 ∨ c = -1) (hcd : d = c) (a : GI)
    (h : GI.smul (c + d) a = GI.zero) : a = GI.zero := by
  cases a with
  | mk x y =>
    simp only [GI.smul, GI.zero, GI.mk.injEq] at h ⊢
    rcases hc with hc | hc <;> subst hcd <;> subst hc <;> omega

theorem scalar_diag (m : Int) {n : Nat} (i : Fin n) : scalar m i i = ⟨m * m, 0⟩ := by simp [scalar]

theorem zero_ne_sq (m : Int) (hm : m ≠ 0) : GI.zero ≠ ⟨m * m, 0⟩ := by
  intro h; simp only [GI.zero, GI.mk.injEq] at h; exact sq_ne_zero m hm h.1.symm

/-- On two docks a matrix β needs opposite boosts, and is then off the diagonal, in span{X, Y}. -/
theorem rest_letter_two (s : Fin 2 → Int) (hs : ∀ i, s i = 1 ∨ s i = -1) (B : Fin 2 → Fin 2 → GI) (m : Int)
    (hm : m ≠ 0) (ha : anticomm s B) (hsq : ∀ i j, sq2 B i j = scalar m i j) :
    s 0 = - s 1 ∧ B 0 0 = GI.zero ∧ B 1 1 = GI.zero := by
  have e00 := zero_of_equal_signs (s 0) (s 0) (hs 0) rfl (B 0 0) (ha 0 0)
  have e11 := zero_of_equal_signs (s 1) (s 1) (hs 1) rfl (B 1 1) (ha 1 1)
  refine ⟨?_, e00, e11⟩
  rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1
  · exfalso
    have e01 := zero_of_equal_signs (s 0) (s 1) (hs 0) (by omega) (B 0 1) (ha 0 1)
    have q := hsq 0 0
    rw [show sq2 B 0 0 = GI.add (GI.mul (B 0 0) (B 0 0)) (GI.mul (B 0 1) (B 1 0)) from rfl, e00, e01,
      GI.zero_mul, GI.zero_mul, GI.add_zero, scalar_diag] at q
    exact zero_ne_sq m hm q
  · omega
  · omega
  · exfalso
    have e01 := zero_of_equal_signs (s 0) (s 1) (hs 0) (by omega) (B 0 1) (ha 0 1)
    have q := hsq 0 0
    rw [show sq2 B 0 0 = GI.add (GI.mul (B 0 0) (B 0 0)) (GI.mul (B 0 1) (B 1 0)) from rfl, e00, e01,
      GI.zero_mul, GI.zero_mul, GI.add_zero, scalar_diag] at q
    exact zero_ne_sq m hm q

/-- On two docks with opposite boosts the exchange X is a matrix β. -/
theorem rest_letter_two_exists :
    anticomm (n := 2) (fun i => if i = 0 then 1 else -1) (fun i j => if i = j then GI.zero else GI.one) ∧
    ∀ i j, sq2 (fun i j => if i = j then GI.zero else GI.one) i j = scalar 1 i j := by
  constructor
  · unfold anticomm; decide
  · unfold sq2 scalar; decide

/-! ## B4.2 The matrix β on any number of docks (Lemma "Two docks") -/

theorem sumTo_congr (f g : Nat → GI) : ∀ n, (∀ k, k < n → f k = g k) → sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, h => by
    show GI.add (sumTo f n) (f n) = GI.add (sumTo g n) (g n)
    rw [sumTo_congr f g n (fun k hk => h k (by omega)), h n (by omega)]
theorem sumTo_zero : ∀ n, sumTo (fun _ => GI.zero) n = GI.zero
  | 0 => rfl
  | n + 1 => by show GI.add _ GI.zero = _; rw [GI.add_zero, sumTo_zero n]
theorem sumTo_add (f g : Nat → GI) : ∀ n,
    sumTo (fun k => GI.add (f k) (g k)) n = GI.add (sumTo f n) (sumTo g n)
  | 0 => by show GI.zero = GI.add GI.zero GI.zero; rw [GI.add_zero]
  | n + 1 => by
    show GI.add (sumTo _ n) (GI.add (f n) (g n)) = GI.add (GI.add (sumTo f n) (f n)) (GI.add (sumTo g n) (g n))
    rw [sumTo_add f g n, GI.add_add_add_comm]
theorem sumTo_smul (c : Int) (f : Nat → GI) : ∀ n, sumTo (fun k => GI.smul c (f k)) n = GI.smul c (sumTo f n)
  | 0 => (GI.smul_zero c).symm
  | n + 1 => by
    show GI.add (sumTo _ n) (GI.smul c (f n)) = GI.smul c (GI.add (sumTo f n) (f n))
    rw [sumTo_smul c f n, GI.smul_add]
theorem sumTo_neg (f : Nat → GI) : ∀ n, sumTo (fun k => GI.neg (f k)) n = GI.neg (sumTo f n)
  | 0 => GI.neg_zero.symm
  | n + 1 => by
    show GI.add (sumTo _ n) (GI.neg (f n)) = GI.neg (GI.add (sumTo f n) (f n))
    rw [sumTo_neg f n, GI.neg_add]
/-- The two orders of a double sum agree. -/
theorem sumTo_swap (g : Nat → Nat → GI) (b : Nat) : ∀ a,
    sumTo (fun i => sumTo (g i) b) a = sumTo (fun k => sumTo (fun i => g i k) a) b
  | 0 => (sumTo_zero b).symm
  | a + 1 => by
    show GI.add (sumTo (fun i => sumTo (g i) b) a) (sumTo (g a) b) =
      sumTo (fun k => GI.add (sumTo (fun i => g i k) a) (g a k)) b
    rw [sumTo_add, sumTo_swap g b a]
/-- Integer sums, and the real part of a sum. -/
def isum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => isum f k + f k
theorem sumTo_re (f : Nat → GI) : ∀ n, (sumTo f n).re = isum (fun k => (f k).re) n
  | 0 => rfl
  | n + 1 => by show (sumTo f n).re + (f n).re = isum _ n + (f n).re; rw [sumTo_re f n]
theorem isum_mul (f : Nat → Int) (c : Int) : ∀ n, isum (fun k => f k * c) n = isum f n * c
  | 0 => by simp [isum]
  | n + 1 => by show isum _ n + f n * c = (isum f n + f n) * c; rw [isum_mul f c n, Int.add_mul]

/-- The entries and signs of a matrix on n docks, indexed by numbers. -/
def bN {n : Nat} (B : Fin n → Fin n → GI) (i j : Nat) : GI :=
  if h : i < n ∧ j < n then B ⟨i, h.1⟩ ⟨j, h.2⟩ else GI.zero
def sN {n : Nat} (s : Fin n → Int) (i : Nat) : Int := if h : i < n then s ⟨i, h⟩ else 0
/-- The sum of the boost signs. -/
def signSum {n : Nat} (s : Fin n → Int) : Int := isum (sN s) n

theorem sqN_eq {n : Nat} (B : Fin n → Fin n → GI) (i j : Nat) (hi : i < n) (hj : j < n) :
    sqN B ⟨i, hi⟩ ⟨j, hj⟩ = sumTo (fun k => GI.mul (bN B i k) (bN B k j)) n :=
  sumTo_congr _ _ n (fun k hk => by simp [bN, hi, hj, hk])

/-- At every pair of docks, the sign of the first may be replaced by minus the sign of the second, since the matrix β vanishes between docks
of one sign. -/
theorem sign_trade {n : Nat} (s : Fin n → Int) (hs : ∀ i, s i = 1 ∨ s i = -1) (B : Fin n → Fin n → GI)
    (ha : anticomm s B) (i k : Nat) (hi : i < n) (hk : k < n) :
    GI.smul (sN s i) (GI.mul (bN B i k) (bN B k i)) = GI.smul (-(sN s k)) (GI.mul (bN B i k) (bN B k i)) := by
  have e1 : sN s i = s ⟨i, hi⟩ := by simp [sN, hi]
  have e2 : sN s k = s ⟨k, hk⟩ := by simp [sN, hk]
  have eb : bN B i k = B ⟨i, hi⟩ ⟨k, hk⟩ := by simp [bN, hi, hk]
  rw [e1, e2, eb]
  rcases hs ⟨i, hi⟩ with h1 | h1 <;> rcases hs ⟨k, hk⟩ with h2 | h2
  · rw [zero_of_equal_signs (s ⟨i, hi⟩) (s ⟨k, hk⟩) (hs _) (by omega) _ (ha _ _), GI.zero_mul, GI.smul_zero,
      GI.smul_zero]
  · rw [h1, h2]; try rfl
  · rw [h1, h2]; try rfl
  · rw [zero_of_equal_signs (s ⟨i, hi⟩) (s ⟨k, hk⟩) (hs _) (by omega) _ (ha _ _), GI.zero_mul, GI.smul_zero,
      GI.smul_zero]

/-- LEMMA "Two docks", the balance. A matrix β on n docks, for any n, needs the boost signs to sum to zero: half the docks carry each sign.
The signed trace Σ_i s_i (B²)_ii is m² Σ_i s_i, and it is its own negative, since B joins only docks of opposite sign and the two orders of
the double sum agree. -/
theorem signs_balance {n : Nat} (s : Fin n → Int) (hs : ∀ i, s i = 1 ∨ s i = -1) (B : Fin n → Fin n → GI)
    (m : Int) (hm : m ≠ 0) (ha : anticomm s B) (hsq : ∀ i j, sqN B i j = scalar m i j) : signSum s = 0 := by
  let T := sumTo (fun i => GI.smul (sN s i) (sumTo (fun k => GI.mul (bN B i k) (bN B k i)) n)) n
  have hA : T = sumTo (fun i => GI.smul (sN s i) ⟨m * m, 0⟩) n :=
    sumTo_congr _ _ n (fun i hi => by
      rw [← sqN_eq B i i hi hi, hsq, scalar_diag])
  have hB : T = GI.neg (sumTo (fun k => GI.smul (sN s k) (sumTo (fun i => GI.mul (bN B k i) (bN B i k)) n)) n) := by
    have step1 : T = sumTo (fun i => sumTo (fun k => GI.smul (sN s i) (GI.mul (bN B i k) (bN B k i))) n) n :=
      sumTo_congr _ _ n (fun i _ => (sumTo_smul _ _ n).symm)
    have step2 : sumTo (fun i => sumTo (fun k => GI.smul (sN s i) (GI.mul (bN B i k) (bN B k i))) n) n =
        sumTo (fun i => sumTo (fun k => GI.smul (-(sN s k)) (GI.mul (bN B i k) (bN B k i))) n) n :=
      sumTo_congr _ _ n (fun i hi => sumTo_congr _ _ n (fun k hk => sign_trade s hs B ha i k hi hk))
    have step3 := sumTo_swap (fun i k => GI.smul (-(sN s k)) (GI.mul (bN B i k) (bN B k i))) n n
    have step4 : sumTo (fun k => sumTo (fun i => GI.smul (-(sN s k)) (GI.mul (bN B i k) (bN B k i))) n) n =
        sumTo (fun k => GI.neg (GI.smul (sN s k) (sumTo (fun i => GI.mul (bN B k i) (bN B i k)) n))) n :=
      sumTo_congr _ _ n (fun k _ => by
        rw [← GI.smul_neg, ← sumTo_smul]
        exact sumTo_congr _ _ n (fun i _ => by rw [GI.mul_comm]))
    rw [step1, step2, step3, step4, sumTo_neg]
  have hre : T.re = 0 := by
    have h : T.re = (GI.neg T).re := congrArg GI.re hB
    simp only [GI.neg] at h
    omega
  rw [hA, sumTo_re] at hre
  have hre' : isum (fun k => sN s k * (m * m)) n = 0 := by
    simpa [GI.smul] using hre
  rw [isum_mul] at hre'
  rcases Int.mul_eq_zero.mp hre' with h | h
  · exact h
  · exact absurd h (sq_ne_zero m hm)

/-- Signs ±1 that sum to zero come in an even number. -/
theorem isum_parity {n : Nat} (s : Fin n → Int) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    ∀ k, k ≤ n → (isum (sN s) k + k) % 2 = 0
  | 0, _ => by simp [isum]
  | k + 1, hk => by
    have ih := isum_parity s hs k (by omega)
    have e : sN s k = s ⟨k, by omega⟩ := by simp [sN, show k < n by omega]
    show (isum (sN s) k + sN s k + ((k : Int) + 1)) % 2 = 0
    rw [e]; rcases hs ⟨k, by omega⟩ with h | h <;> rw [h] <;> omega
theorem even_of_balance {n : Nat} (s : Fin n → Int) (hs : ∀ i, s i = 1 ∨ s i = -1) (h : signSum s = 0) :
    n % 2 = 0 := by
  have := isum_parity s hs n (Nat.le_refl n)
  unfold signSum at h; rw [h] at this; omega

/-- The matrix β vanishes on the diagonal, so it is traceless: its rest states, the +1 eigenspace of an involution of trace zero, are n/2
spin doublets. -/
theorem rest_letter_traceless {n : Nat} (s : Fin n → Int) (hs : ∀ i, s i = 1 ∨ s i = -1) (B : Fin n → Fin n → GI)
    (ha : anticomm s B) (i : Fin n) : B i i = GI.zero :=
  zero_of_equal_signs (s i) (s i) (hs i) rfl _ (ha i i)

/-- On an even number of docks, pair each dock with the next and give the two opposite signs: the exchange within each pair is a matrix
β. -/
def partner (i : Nat) : Nat := if i % 2 = 0 then i + 1 else i - 1
def pairSigns (n : Nat) : Fin n → Int := fun i => if i.val % 2 = 0 then 1 else -1
def pairExchange (n : Nat) : Fin n → Fin n → GI := fun i j => if j.val = partner i.val then GI.one else GI.zero

theorem partner_partner (i : Nat) : partner (partner i) = i := by
  unfold partner; split <;> split <;> omega
theorem indicator_sum (a : Nat) (x : GI) : ∀ n, sumTo (fun k => if k = a then x else GI.zero) n =
    if a < n then x else GI.zero
  | 0 => by simp [sumTo]
  | n + 1 => by
    show GI.add (sumTo _ n) (if n = a then x else GI.zero) = _
    rw [indicator_sum a x n]
    by_cases h1 : a < n
    · have : n ≠ a := by omega
      simp [h1, this, show a < n + 1 by omega, GI.add_zero]
    · by_cases h2 : n = a
      · subst h2; simp [GI.zero_add]
      · simp [h1, h2, show ¬ a < n + 1 by omega, GI.add_zero]

theorem pair_rest_letter (n : Nat) (hn : n % 2 = 0) : RestLetter n := by
  refine ⟨pairSigns n, pairExchange n, 1, fun i => ?_, by decide, fun i j => ?_, fun i j => ?_⟩
  · unfold pairSigns; split <;> simp
  · unfold pairExchange pairSigns
    by_cases h : j.val = partner i.val
    · have : (if i.val % 2 = 0 then (1 : Int) else -1) + (if j.val % 2 = 0 then 1 else -1) = 0 := by
        rw [h]; unfold partner; split <;> split <;> first | rfl | omega
      rw [this]; simp [GI.smul, GI.zero]
    · simp [h, GI.smul_zero]
  · have hterm : ∀ k (hk : k < n), GI.mul (pairExchange n i ⟨k, hk⟩) (pairExchange n ⟨k, hk⟩ j) =
        if k = partner i.val then (if j.val = partner (partner i.val) then GI.one else GI.zero) else GI.zero := by
      intro k hk
      unfold pairExchange
      by_cases h1 : k = partner i.val
      · subst h1
        by_cases h2 : j.val = partner (partner i.val)
        · simp [h2]; rfl
        · simp [h2, GI.mul_zero]
      · simp [h1, GI.zero_mul]
    have hlt : partner i.val < n := by
      have := i.isLt; unfold partner; split <;> omega
    show sumTo _ n = _
    rw [sumTo_congr _ (fun k => if k = partner i.val then
        (if j.val = partner (partner i.val) then GI.one else GI.zero) else GI.zero) n
        (fun k hk => by simp only [hk, dite_true]; exact hterm k hk),
      indicator_sum]
    simp only [hlt, ↓reduceIte, partner_partner]
    unfold scalar
    by_cases h : i = j
    · subst h; simp; rfl
    · have : j.val ≠ i.val := fun e => h (Fin.ext e.symm)
      simp [h, this]

/-- LEMMA "Two docks". On any number of docks a matrix β exists exactly when the number is even: half the docks carry each boost sign, and
the rest states are then n/2 spin doublets. A body is measured at a nonzero even number of docks, and its rest states are one spin doublet
exactly at two. -/
theorem rest_letter_iff (n : Nat) : RestLetter n ↔ n % 2 = 0 :=
  ⟨fun ⟨s, B, m, hs, hm, ha, hsq⟩ => even_of_balance s hs (signs_balance s hs B m hm ha hsq),
   pair_rest_letter n⟩
theorem body_iff_even (n : Nat) : Body n ↔ 0 < n ∧ n % 2 = 0 := by
  unfold Body; rw [rest_letter_iff]

/-- On the filled core, where at most three docks are measured, a body is measured at exactly two. -/
theorem body_iff (n : Nat) (hn : n ≤ 3) : Body n ↔ n = 2 := by
  rw [body_iff_even]; omega

/-! ## B4.3 The charge (Proposition "Charge") -/

/-- The generator of a phase e^{iθ} of a dock qubit, i·1. -/
def phaseGen : Mat GI := Mat.scaleG GI.I I2

/-- PROPOSITION "Charge", the measured ends. At a bra dock they take the conjugate of the bra end, which changes by A⁻† (`atBra`) and so
keeps a phase as a ket end does, while the bra end itself changes by A⁻ᵀ, which reverses it. A charge the same at both docks, q·1, commutes
with the rotations, the boosts, and the matrix β; a charge opposite at the docks, Z ⊗ 1 = -γ⁵, anticommutes with the matrix β. The charge
densities of the vector and axial-vector vertices γ^μ and γ⁵γ^μ, γ⁰γ⁰ and γ⁰γ⁵γ⁰, are 1 and -γ⁵, so a charge density the same at both docks
is that of γ^μ. -/
theorem charge_register :
    atBra phaseGen = phaseGen ∧
    Mat.scaleG (GI.neg GI.one) (transposeM phaseGen) = Mat.scaleG (GI.neg GI.one) phaseGen ∧
    [0, 1, 2].all (fun k => Mat.comm (Mat.idG 4) (twoJ k) == Mat.zeroG 4 &&
      Mat.comm (Mat.idG 4) (twoK k) == Mat.zeroG 4) = true ∧
    Mat.comm (Mat.idG 4) beta = Mat.zeroG 4 ∧
    gam5 = Mat.scaleG (GI.neg GI.one) (Mat.kronG sZ I2) ∧
    Mat.acomm (Mat.kronG sZ I2) beta = Mat.zeroG 4 ∧
    Mat.mulG (gam 0) (gam 0) = Mat.idG 4 ∧
    Mat.mulG (gam 0) (Mat.mulG gam5 (gam 0)) = Mat.scaleG (GI.neg GI.one) gam5 := by
  decide +kernel

/-- Two Gaussian integers are equal exactly when their parts are. -/
theorem GI.eq_iff (a b : GI) : a = b ↔ a.re = b.re ∧ a.im = b.im := by
  cases a; cases b; simp

/-- A general operator on the measured ends, by its sixteen entries. -/
def gen4 (b : Nat → Nat → GI) : Mat GI := Mat.tabulate 4 4 b

/-- PROPOSITION "Charge", the commutant. An operator on the measured ends that commutes with the rotations 2J₁ and 2J₃, the boost 2K₃, and
the matrix β is a multiple of the identity, and so, a fortiori, is one that commutes with every rotation, every boost, and the matrix β: the
charge is q·1. -/
theorem commutant_scalar (b : Nat → Nat → GI)
    (h1 : Mat.comm (gen4 b) (twoJ 0) = Mat.zeroG 4) (h3 : Mat.comm (gen4 b) (twoJ 2) = Mat.zeroG 4)
    (hk : Mat.comm (gen4 b) (twoK 2) = Mat.zeroG 4) (hb : Mat.comm (gen4 b) beta = Mat.zeroG 4) :
    gen4 b = Mat.scaleG (b 0 0) (Mat.idG 4) := by
  simp [gen4, Mat.comm, Mat.subG, Mat.mulG, Mat.tabulate, Mat.get, Mat.zeroG, Mat.idG, Mat.scaleG, twoJ, twoK, beta,
    sig, sX, sZ, I2, Mat.kronG, List.range, List.range.loop, GI.sub, GI.add, GI.neg, GI.mul, GI.zero, GI.one, GI.I,
    GI.mk.injEq] at h1 h3 hk hb ⊢
  simp only [GI.eq_iff]
  repeat' constructor
  all_goals omega

/-- The projector onto one dock, the dock index first. -/
def dockProj (i : Nat) : Mat GI := Mat.tabulate 4 4 (fun r c => if r == c && r / 2 == i then GI.one else GI.zero)

/-- The commutant without the matrix β. An operator on the measured ends that commutes with the rotations 2J₁ and 2J₃ and the boost 2K₃ is a
combination of the projectors onto the two docks: a label that need not commute with the matrix β may take one value at each dock, and the
matrix β makes the two equal (`commutant_scalar`). -/
theorem commutant_handed (b : Nat → Nat → GI)
    (h1 : Mat.comm (gen4 b) (twoJ 0) = Mat.zeroG 4) (h3 : Mat.comm (gen4 b) (twoJ 2) = Mat.zeroG 4)
    (hk : Mat.comm (gen4 b) (twoK 2) = Mat.zeroG 4) :
    gen4 b = Mat.addG (Mat.scaleG (b 0 0) (dockProj 0)) (Mat.scaleG (b 2 2) (dockProj 1)) := by
  simp [gen4, dockProj, Mat.comm, Mat.subG, Mat.mulG, Mat.addG, Mat.tabulate, Mat.get, Mat.zeroG, Mat.scaleG,
    twoJ, twoK, sig, sX, sZ, I2, Mat.kronG, Mat.idG, List.range, List.range.loop, GI.sub, GI.add, GI.neg, GI.mul,
    GI.zero, GI.one, GI.I, GI.mk.injEq] at h1 h3 hk ⊢
  simp only [GI.eq_iff]
  repeat' constructor
  all_goals omega

/-! ## B4.4 The labels at the measured docks -/

/-- The Ward identity on a network, link by link: a conserved number, a weight W(d) on each end dimension d, couples exactly when its
weights agree at the two ends of every link. -/
def Network.wardOk (w : Network) (W : Nat → Int) : Bool := w.links.all (fun l => W (w.dim l.1) == W (w.dim l.2))

/-- On each of networks E, M, and T, the Ward identity holds for a conserved number exactly when its weights at qubit, qutrit, and ququart
ends are equal: the one number that couples is the uniform one, the charge. -/
theorem ward_uniform (W : Nat → Int) :
    (networkE.wardOk W = true ↔ W 2 = W 3 ∧ W 3 = W 4) ∧ (networkM.wardOk W = true ↔ W 2 = W 3 ∧ W 3 = W 4) ∧
    (networkT.wardOk W = true ↔ W 2 = W 3 ∧ W 3 = W 4) := by
  simp only [Network.wardOk, networkE, networkM, networkT, Network.dim, List.all_cons, List.all_nil, List.getD_cons_zero,
    List.getD_cons_succ, Bool.and_true, Bool.and_eq_true, beq_iff_eq, true_and, and_true]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  all_goals (repeat' constructor) <;> omega

/-- The free slots of a network: the sites with fewer links than their dimension. -/
def Network.freeSlots (w : Network) : List Nat := (List.range w.size).filter (fun i => decide (w.degree i < w.dim i))

/-- Where the observables sit (Sec. S2, States): on networks E, M, and T the free slots are exactly the three docks, each a qubit
with one link and one free slot: the two docks measured and the dock on a dark link. -/
theorem free_slots :
    [networkE, networkM, networkT].map Network.freeSlots = [[6, 7, 8], [7, 11, 12], [8, 15, 16]] ∧
    [networkE, networkM, networkT].all (fun w => w.freeSlots.all (fun i => w.isDock i)) = true ∧
    [networkE, networkM, networkT].map (fun w => w.freeSlots.filter (fun i => !(w.measuredDocks.contains i))) = [[6], [7], [8]] ∧
    [networkE, networkM, networkT].all (fun w => w.freeSlots.all (fun i => w.measuredDocks.contains i ||
      !(Network.measurable (w.genre (w.link (w.dockLink i)))))) = true := by
  decide +kernel

/-! ## B4.5 The pairing of the docks (Lemma "Lorentz group at a qubit end") -/

/-- The law of a bra end, a readout's dual index, A⁻ᵀ, whose generator is -Xᵀ. -/
def braLaw (X : Mat GI) : Mat GI := Mat.scaleG (GI.neg GI.one) (transposeM X)
/-- The entrywise conjugate of a matrix, and ε = iσ_y on a qubit. -/
def conjM (m : Mat GI) : Mat GI := m.map (·.map conjG)
def eps2 : Mat GI := [[GI.zero, GI.one], [GI.neg GI.one, GI.zero]]
/-- A pairing χᵀ B ξ of two ends whose laws have the generators L₁ and L₂ changes at first order by
χᵀ (L₁ᵀ B + B L₂) ξ. -/
def pairDefect (L1 L2 B : Mat GI) : Mat GI := Mat.addG (Mat.mulG (transposeM L1) B) (Mat.mulG B L2)
/-- A general pairing of two qubit ends, by its four entries. -/
def gen2 (b : Nat → Nat → GI) : Mat GI := Mat.tabulate 2 2 b

/-- LEMMA "Lorentz group at a qubit end", the pairing of the docks. The contraction of a ket end with a bra end is unchanged by each of the
six generators of SL(2,ℂ) and by the phase; a pairing of two ket ends by ε is unchanged by the six but the phase multiplies it by 2i, for
its two units; and the conjugate of a bra end's law is the law of the measured ends at a bra dock, which keeps the phase. The first, second,
and last three conjuncts are identities that hold for every matrix (Xᵀ - Xᵀ = 0 and conj(-Xᵀ) = -X†); the content of the lemma is in the ε
conjuncts and the three uniqueness theorems below. -/
theorem join_pairing :
    (List.range 6).all (fun a => pairDefect (slGen a) (braLaw (slGen a)) I2 == Mat.zeroG 2) = true ∧
    pairDefect phaseGen (braLaw phaseGen) I2 = Mat.zeroG 2 ∧
    (List.range 6).all (fun a => pairDefect (slGen a) (slGen a) eps2 == Mat.zeroG 2) = true ∧
    pairDefect phaseGen phaseGen eps2 = Mat.scaleG ⟨0, 2⟩ eps2 ∧
    (List.range 6).all (fun a => conjM (braLaw (slGen a)) == atBra (slGen a)) = true ∧
    conjM (braLaw phaseGen) = atBra phaseGen ∧ atBra phaseGen = phaseGen := by
  decide +kernel

/-- LEMMA "Lorentz group at a qubit end", the contraction is the only pairing of a ket end with a bra end: one unchanged by the boosts σ₁
and σ₃ is a multiple of it. -/
theorem ket_bra_pairing_scalar (b : Nat → Nat → GI)
    (hx : pairDefect sX (braLaw sX) (gen2 b) = Mat.zeroG 2) (hz : pairDefect sZ (braLaw sZ) (gen2 b) = Mat.zeroG 2) :
    gen2 b = Mat.scaleG (b 0 0) I2 := by
  simp [gen2, pairDefect, braLaw, transposeM, Mat.addG, Mat.mulG, Mat.tabulate, Mat.get, Mat.zeroG, Mat.idG,
    Mat.scaleG, sX, sZ, I2, List.range, List.range.loop, GI.add, GI.neg, GI.mul, GI.zero, GI.one,
    GI.mk.injEq] at hx hz ⊢
  simp only [GI.eq_iff]
  repeat' constructor
  all_goals omega

/-- LEMMA "Lorentz group at a qubit end", no pairing of two ket ends survives the phase. -/
theorem ket_ket_pairing_zero (b : Nat → Nat → GI)
    (hp : pairDefect phaseGen phaseGen (gen2 b) = Mat.zeroG 2) : gen2 b = Mat.zeroG 2 := by
  simp [gen2, pairDefect, phaseGen, transposeM, Mat.addG, Mat.mulG, Mat.tabulate, Mat.get, Mat.zeroG, Mat.idG,
    Mat.scaleG, I2, List.range, List.range.loop, GI.add, GI.mul, GI.zero, GI.one, GI.I,
    GI.mk.injEq] at hp ⊢
  simp only [GI.eq_iff]
  repeat' constructor
  all_goals omega

/-- LEMMA "Lorentz group at a qubit end", no pairing of two bra ends survives the phase. -/
theorem bra_bra_pairing_zero (b : Nat → Nat → GI)
    (hp : pairDefect (braLaw phaseGen) (braLaw phaseGen) (gen2 b) = Mat.zeroG 2) : gen2 b = Mat.zeroG 2 := by
  simp [gen2, pairDefect, braLaw, phaseGen, GI.neg, transposeM, Mat.addG, Mat.mulG, Mat.tabulate, Mat.get, Mat.zeroG, Mat.idG,
    Mat.scaleG, I2, List.range, List.range.loop, GI.add, GI.mul, GI.zero, GI.one, GI.I,
    GI.mk.injEq] at hp ⊢
  simp only [GI.eq_iff]
  repeat' constructor
  all_goals omega

/-! ## B5. Three generations and the one doublet (Proposition "Bodies") -/

/-- There are 27 fillings of the core. Each obeys the valence rule and saturates the core: every core qutrit is
an end of three links, its two core links and its piece. -/
theorem fillings_fill_the_core :
    fillings.length = 27 ∧
    fillings.all (fun p => (build p).valenceOk && [0, 1, 2].all (fun c => (build p).degree c == 3)) = true := by
  decide +kernel

/-- The measured docks: with h hubs and ℓ leaves, n = 3 - h + ℓ (a dock at each corner without a hub, and each leaf; a hub's bare (2,4) link
is a dock on a dark (2,4) link). -/
theorem docks_measured_count :
    fillings.all (fun p => (build p).measuredDocks.length == 3 - hubCount p + leafCount p) = true := by
  decide +kernel

/-- At most three docks are measured; none exactly when every corner has a bare hub; and two exactly when ℓ = h - 1, which needs a hub. -/
theorem docks_measured_range :
    fillings.all (fun p => decide ((build p).measuredDocks.length ≤ 3)) = true ∧
    fillings.all (fun p => ((build p).measuredDocks.length == 0) == decide (p = (.hub, .hub, .hub))) = true ∧
    fillings.all (fun p => ((build p).measuredDocks.length == 2) ==
      (decide (1 ≤ hubCount p) && leafCount p + 1 == hubCount p)) = true := by
  decide +kernel

/-- The fillings measured at two docks, each with a relabeling of its sites onto the network of its generation, the
number of its hubs: site i of the built network is site perm[i] of network E, M, or T. -/
def ladder : List ((Piece × Piece × Piece) × List Nat) := [
  ((.dock, .dock, .hub), [1, 2, 0, 7, 8, 3, 4, 5, 6]),
  ((.dock, .hub, .dock), [1, 0, 2, 7, 3, 4, 5, 6, 8]),
  ((.dock, .hub, .hubLeaf), [2, 0, 1, 12, 3, 5, 6, 7, 4, 8, 9, 10, 11]),
  ((.dock, .hubLeaf, .hub), [2, 1, 0, 12, 4, 8, 9, 10, 11, 3, 5, 6, 7]),
  ((.hub, .dock, .dock), [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  ((.hub, .dock, .hubLeaf), [0, 2, 1, 3, 5, 6, 7, 12, 4, 8, 9, 10, 11]),
  ((.hub, .hubLeaf, .dock), [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11, 12]),
  ((.hub, .hubLeaf, .hubLeaf), [0, 1, 2, 3, 6, 7, 8, 4, 9, 10, 11, 15, 5, 12, 13, 14, 16]),
  ((.hubLeaf, .dock, .hub), [1, 2, 0, 4, 8, 9, 10, 11, 12, 3, 5, 6, 7]),
  ((.hubLeaf, .hub, .dock), [1, 0, 2, 4, 8, 9, 10, 11, 3, 5, 6, 7, 12]),
  ((.hubLeaf, .hub, .hubLeaf), [1, 0, 2, 4, 9, 10, 11, 15, 3, 6, 7, 8, 5, 12, 13, 14, 16]),
  ((.hubLeaf, .hubLeaf, .hub), [1, 2, 0, 4, 9, 10, 11, 15, 5, 12, 13, 14, 16, 3, 6, 7, 8])]
/-- One filling of each generation: a hub at the first corner, and the second and third corners in turn. -/
def canonical : Nat → Piece × Piece × Piece
  | 1 => (.hub, .dock, .dock)
  | 2 => (.hub, .hubLeaf, .dock)
  | _ => (.hub, .hubLeaf, .hubLeaf)
/-- The fillings obtained by permuting the corners, the symmetry of the core. -/
def cornerOrbit (p : Piece × Piece × Piece) : List (Piece × Piece × Piece) :=
  let (a, b, c) := p
  [(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)]
/-- The fillings measured at two docks are those of the ladder. -/
theorem two_dock_fillings : fillings.filter (fun p => (build p).measuredDocks.length == 2) = ladder.map Prod.fst := by
  decide +kernel

/-- The ladder: each of its fillings has one, two, or three hubs, is a corner permutation of the one filling of
its generation, and is carried onto network E, M, or T by its relabeling. -/
theorem ladder_relabels :
    ladder.all (fun r => [1, 2, 3].contains (hubCount r.1) && (cornerOrbit (canonical (hubCount r.1))).contains r.1 &&
      relabels r.2 (build r.1) (generation (hubCount r.1))) = true := by
  decide +kernel

/-- A relabeling keeps the number of sites. -/
theorem relabels_size (perm : List Nat) (a b : Network) (h : relabels perm a b = true) : a.size = b.size := by
  have hd : dimsAgree perm a b = true := by
    simp only [relabels, Bool.and_eq_true] at h; exact h.1.1.1.2
  simp only [dimsAgree, Bool.and_eq_true, beq_iff_eq] at hd; exact hd.1

/-- The networks E, M, and T have 9, 13, and 17 sites and 1, 2, and 3 hubs, and a filling of the core has as many
sites as one of them exactly when it is measured at two docks. -/
theorem sizes :
    (networkE.size, networkM.size, networkT.size) = (9, 13, 17) ∧
    (networkE.hubs.length, networkM.hubs.length, networkT.hubs.length) = (1, 2, 3) ∧
    fillings.all (fun p => ([1, 2, 3].any (fun g => (build p).size == (generation g).size)) ==
      ((build p).measuredDocks.length == 2)) = true := by
  decide +kernel

/-- PROPOSITION "Bodies". On the filled core, a network is a body exactly when a relabeling of its sites carries it onto network E, M, or T.
The bodies are the corner permutations of one filling each with one, two, and three hubs (`ladder_relabels`): three generations. -/
theorem three_generations :
    ∀ p ∈ fillings, Body (build p).measuredDocks.length ↔
      ∃ g ∈ [1, 2, 3], ∃ perm : List Nat, relabels perm (build p) (generation g) = true := by
  intro p hp
  have h3 : (build p).measuredDocks.length ≤ 3 := of_decide_eq_true (List.all_eq_true.mp docks_measured_range.1 p hp)
  have hs := List.all_eq_true.mp sizes.2.2 p hp
  rw [body_iff _ h3]
  constructor
  · intro h2
    have hm : p ∈ ladder.map Prod.fst := by
      rw [← two_dock_fillings, List.mem_filter]; simp [hp, h2]
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    have hl := List.all_eq_true.mp ladder_relabels r hr
    simp only [Bool.and_eq_true] at hl
    exact ⟨hubCount r.1, by simpa using hl.1.1, r.2, hl.2⟩
  · rintro ⟨g, hg, perm, hrel⟩
    have hsz := relabels_size perm _ _ hrel
    have ha : ([1, 2, 3].any (fun g => (build p).size == (generation g).size)) = true :=
      List.any_eq_true.mpr ⟨g, hg, by simp [hsz]⟩
    rw [ha] at hs
    simpa using hs

/-- On the core, Lemma "Coupling at the ends"'s condition holds exactly when every corner is filled. An empty corner is a free slot off the
docks on a core qutrit, and a line attached there passes a pair into the core; a filled core leaves free slots only at docks. The 64 ordered
ways to fill or leave each corner include the 27 of Proposition "Bodies". -/
theorem lemma1_fills_the_core :
    allFillings.length = 64 ∧
    allFillings.all (fun p => (buildAny p).lemma1Condition == isFilled p) = true ∧
    allFillings.all (fun p => !isFilled p || fillings.any (fun q => buildAny p == build q)) = true := by
  decide +kernel

theorem filled_of_lemma1 (p : Option Piece × Option Piece × Option Piece) (hp : p ∈ allFillings)
    (h : (buildAny p).lemma1Condition = true) : ∃ q ∈ fillings, buildAny p = build q := by
  have h1 := List.all_eq_true.mp lemma1_fills_the_core.2.1 p hp
  have hf : isFilled p = true := by rw [h] at h1; cases hc : isFilled p <;> simp_all
  have h2 := List.all_eq_true.mp lemma1_fills_the_core.2.2 p hp
  rw [hf] at h2
  simp only [Bool.not_true, Bool.false_or] at h2
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h2
  exact ⟨q, hq, beq_iff_eq.mp e⟩

/-- PROPOSITION "Bodies" UNDER LEMMA "Coupling at the ends"'S CONDITION. With a corner allowed to stay empty, a network on the core that
meets the condition of Lemma "Coupling at the ends" is a body exactly when a relabeling carries it onto network E, M, or T: the
filled-corner hypothesis is Lemma "Coupling at the ends"'s condition. -/
theorem generations_under_lemma1 :
    ∀ p ∈ allFillings, (buildAny p).lemma1Condition = true →
      (Body (buildAny p).measuredDocks.length ↔
        ∃ g ∈ [1, 2, 3], ∃ perm : List Nat, relabels perm (buildAny p) (generation g) = true) := by
  intro p hp h
  obtain ⟨q, hq, e⟩ := filled_of_lemma1 p hp h
  rw [e]; exact three_generations q hq

/-- THE MEASUREMENT OF A BODY (Lemma "The measurement of a body"). On every filling of the core and at each of its measured docks, the hubs
whose labels the walk by passage leaves open are those of the walk by graph distance that defines the dressing in S₁; and at network M,
among rules for a draw that fix none, one, or both of its labels (k = 0, 1, 2), S₁ is the same from both docks only at k = 0, the walk that
agrees with the two measurements' joint fix (`dressing_by_count`). -/
theorem dressing_by_passage :
    fillings.all (fun p => (build p).measuredDocks.all (fun d => (build p).passUnpassed d == (build p).unpassed d)) = true ∧
    [0, 1, 2].all (fun k => ((networkM.measuredDocks.map (networkM.firstPowerTie k)).eraseDups.length == 1) == (k == 0)) = true ∧
    [networkE, networkM, networkT].all (fun w => w.measuredDocks.all (fun d => w.firstPowerTie 0 d == w.firstPower d)) = true := by
  decide +kernel

/-- THE LABELS THE COUNT FIXES (Lemma "The measurement of a body"). On every filling of the core measured at two docks, the hubs whose
labels the body's two measurements leave open, all but those whose (3,4) link the pairs of both reach, are those of the walk, from either
dock. -/
theorem dressing_by_count :
    fillings.all (fun p => (build p).measuredDocks.length != 2 ||
      (build p).measuredDocks.all (fun d => (build p).unpassed d == (build p).jointOpen)) = true := by
  decide +kernel

/-- THE CORNER PIECES. A ququart at a corner, joined to it by its (3,4) link, meets Lemma "Coupling at the ends"'s condition exactly when it
has three (2,4) links: with fewer, a line attached at its free slot passes a pair onto the (3,4) link. With three, each bare, with a leaf,
or paired with another, the piece has one dock exactly when two (2,4) links are paired, and then an order of its (2,4) links carries the
network onto the hub of `addPiece`, its free (2,4) link bare or with a leaf. -/
theorem hub_forced :
    (legPatterns.filter consistent).all (fun legs =>
      (ququartPiece legs).lemma1Condition == (legs.length == 3)) = true ∧
    (legPatterns.filter (fun legs => consistent legs && legs.length == 3)).all (fun legs =>
      ((ququartPiece legs).dockCount == 3) == (legs.countP Beyond.isPair == 2)) = true ∧
    (legPatterns.filter (fun legs => consistent legs && legs.length == 3 && legs.countP Beyond.isPair == 2)).all
      (fun legs => legOrders.any (fun σ => relabels (legRelabel σ (ququartPiece legs).size) (ququartPiece legs)
        (build (if legs.contains .leaf then .hubLeaf else .hub, .dock, .dock)))) = true := by
  decide +kernel

/-- The check of `one_doublet` with the first corner fixed: over every second and third corner, a network on the core
is measured at two docks with one dark doublet exactly when each corner is a dock, a hub, or a hub with a leaf and
exactly one is a hub. -/
def doubletCheck (a : Option (List Beyond)) : Bool :=
  cornerChoices.all (fun b => cornerChoices.all (fun c =>
    ((buildCorners a b c).measuredDocks.length == 2 && (buildCorners a b c).doublets == 1) ==
      ([cornerKind a, cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind a, cornerKind b, cornerKind c].countP (· == 1) == 1)))

theorem one_doublet_0_0 : (cornerChoices.take 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 0 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 0 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 0 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 0 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_0_1 : (cornerChoices.drop 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 0 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 0 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 0 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 0 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_0 : doubletCheck (cornerChoices.getD 0 none) = true := by
  unfold doubletCheck
  exact all_of_take_drop 8 _ _ one_doublet_0_0 one_doublet_0_1
theorem one_doublet_1_0 : (cornerChoices.take 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 1 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 1 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 1 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 1 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_1_1 : (cornerChoices.drop 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 1 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 1 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 1 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 1 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_1 : doubletCheck (cornerChoices.getD 1 none) = true := by
  unfold doubletCheck
  exact all_of_take_drop 8 _ _ one_doublet_1_0 one_doublet_1_1
theorem one_doublet_2_0 : (cornerChoices.take 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 2 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 2 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 2 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 2 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_2_1 : (cornerChoices.drop 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 2 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 2 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 2 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 2 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_2 : doubletCheck (cornerChoices.getD 2 none) = true := by
  unfold doubletCheck
  exact all_of_take_drop 8 _ _ one_doublet_2_0 one_doublet_2_1
theorem one_doublet_3_0 : (cornerChoices.take 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 3 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 3 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 3 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 3 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_3_1 : (cornerChoices.drop 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 3 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 3 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 3 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 3 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_3 : doubletCheck (cornerChoices.getD 3 none) = true := by
  unfold doubletCheck
  exact all_of_take_drop 8 _ _ one_doublet_3_0 one_doublet_3_1
theorem one_doublet_4_0 : (cornerChoices.take 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 4 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 4 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 4 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 4 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_4_1 : (cornerChoices.drop 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 4 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 4 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 4 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 4 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_4 : doubletCheck (cornerChoices.getD 4 none) = true := by
  unfold doubletCheck
  exact all_of_take_drop 8 _ _ one_doublet_4_0 one_doublet_4_1
theorem one_doublet_5_0 : (cornerChoices.take 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 5 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 5 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 5 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 5 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_5_1 : (cornerChoices.drop 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 5 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 5 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 5 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 5 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_5 : doubletCheck (cornerChoices.getD 5 none) = true := by
  unfold doubletCheck
  exact all_of_take_drop 8 _ _ one_doublet_5_0 one_doublet_5_1
theorem one_doublet_6_0 : (cornerChoices.take 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 6 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 6 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 6 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 6 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_6_1 : (cornerChoices.drop 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 6 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 6 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 6 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 6 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_6 : doubletCheck (cornerChoices.getD 6 none) = true := by
  unfold doubletCheck
  exact all_of_take_drop 8 _ _ one_doublet_6_0 one_doublet_6_1
theorem one_doublet_7_0 : (cornerChoices.take 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 7 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 7 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 7 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 7 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_7_1 : (cornerChoices.drop 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 7 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 7 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 7 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 7 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_7 : doubletCheck (cornerChoices.getD 7 none) = true := by
  unfold doubletCheck
  exact all_of_take_drop 8 _ _ one_doublet_7_0 one_doublet_7_1
theorem one_doublet_8_0 : (cornerChoices.take 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 8 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 8 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 8 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 8 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_8_1 : (cornerChoices.drop 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 8 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 8 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 8 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 8 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_8 : doubletCheck (cornerChoices.getD 8 none) = true := by
  unfold doubletCheck
  exact all_of_take_drop 8 _ _ one_doublet_8_0 one_doublet_8_1
theorem one_doublet_9_0 : (cornerChoices.take 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 9 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 9 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 9 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 9 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_9_1 : (cornerChoices.drop 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 9 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 9 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 9 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 9 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_9 : doubletCheck (cornerChoices.getD 9 none) = true := by
  unfold doubletCheck
  exact all_of_take_drop 8 _ _ one_doublet_9_0 one_doublet_9_1
theorem one_doublet_10_0 : (cornerChoices.take 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 10 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 10 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 10 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 10 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_10_1 : (cornerChoices.drop 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 10 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 10 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 10 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 10 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_10 : doubletCheck (cornerChoices.getD 10 none) = true := by
  unfold doubletCheck
  exact all_of_take_drop 8 _ _ one_doublet_10_0 one_doublet_10_1
theorem one_doublet_11_0 : (cornerChoices.take 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 11 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 11 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 11 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 11 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_11_1 : (cornerChoices.drop 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 11 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 11 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 11 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 11 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_11 : doubletCheck (cornerChoices.getD 11 none) = true := by
  unfold doubletCheck
  exact all_of_take_drop 8 _ _ one_doublet_11_0 one_doublet_11_1
theorem one_doublet_12_0 : (cornerChoices.take 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 12 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 12 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 12 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 12 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_12_1 : (cornerChoices.drop 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 12 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 12 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 12 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 12 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_12 : doubletCheck (cornerChoices.getD 12 none) = true := by
  unfold doubletCheck
  exact all_of_take_drop 8 _ _ one_doublet_12_0 one_doublet_12_1
theorem one_doublet_13_0 : (cornerChoices.take 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 13 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 13 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 13 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 13 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_13_1 : (cornerChoices.drop 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 13 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 13 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 13 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 13 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_13 : doubletCheck (cornerChoices.getD 13 none) = true := by
  unfold doubletCheck
  exact all_of_take_drop 8 _ _ one_doublet_13_0 one_doublet_13_1
theorem one_doublet_14_0 : (cornerChoices.take 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 14 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 14 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 14 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 14 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_14_1 : (cornerChoices.drop 8).all (fun b => cornerChoices.all (fun c =>
    ((buildCorners (cornerChoices.getD 14 none) b c).measuredDocks.length == 2 && (buildCorners (cornerChoices.getD 14 none) b c).doublets == 1) ==
      ([cornerKind (cornerChoices.getD 14 none), cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
        [cornerKind (cornerChoices.getD 14 none), cornerKind b, cornerKind c].countP (· == 1) == 1))) = true := by
  decide +kernel
theorem one_doublet_14 : doubletCheck (cornerChoices.getD 14 none) = true := by
  unfold doubletCheck
  exact all_of_take_drop 8 _ _ one_doublet_14_0 one_doublet_14_1

/-- ONE DOUBLET (Lemma "One doublet", Proposition "Bodies"). With no rule on the docks of a piece, every corner is a (2,3) dock or a ququart
with three (2,4) links, each bare, with a leaf, or paired, fifteen choices. Over all 3375 ordered fillings of the core, a network is
measured at two docks and carries one dark doublet, a dock on a dark link, exactly when each corner is a dock, a hub, or a hub with a leaf
and exactly one is a hub; a hub and a hub with a leaf in the order of `addPiece` rebuild the fillings of `build`, and each of E, M, and T
carries one doublet. -/
theorem one_doublet :
    cornerChoices.length = 15 ∧
    cornerChoices.all doubletCheck = true ∧
    fillings.all (fun p => buildCorners (pieceCorner p.1) (pieceCorner p.2.1) (pieceCorner p.2.2) == build p) = true ∧
    [networkE, networkM, networkT].all (fun w => w.doublets == 1) = true := by
  have h : cornerChoices = [cornerChoices.getD 0 none, cornerChoices.getD 1 none, cornerChoices.getD 2 none, cornerChoices.getD 3 none, cornerChoices.getD 4 none, cornerChoices.getD 5 none, cornerChoices.getD 6 none, cornerChoices.getD 7 none, cornerChoices.getD 8 none, cornerChoices.getD 9 none, cornerChoices.getD 10 none, cornerChoices.getD 11 none, cornerChoices.getD 12 none, cornerChoices.getD 13 none, cornerChoices.getD 14 none] := by decide +kernel
  refine ⟨by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  rw [h]
  simp only [List.all_cons, List.all_nil, one_doublet_0, one_doublet_1, one_doublet_2, one_doublet_3, one_doublet_4, one_doublet_5, one_doublet_6, one_doublet_7, one_doublet_8, one_doublet_9, one_doublet_10, one_doublet_11, one_doublet_12, one_doublet_13, one_doublet_14, Bool.and_true]

/-! ## B6. The rational constants of the cloud, the one-loop constants as averages over the share, and the two-loop
    polarization's rational bookkeeping (arithmetic only) -/

/-- The average over Feynman's parameter, ∫₀¹ Σ c_k x^k dx = Σ c_k/(k + 1), of a polynomial with rational
coefficients, listed from the constant term. -/
def int01 (p : List (Int × Int)) : Int × Int :=
  ((List.range p.length).map (fun k => qmul (p.getD k (0, 1)) (1, (k : Int) + 1))).foldl qadd (0, 1)
def qinv (a : Int × Int) : Int × Int := (a.2, a.1)
/-- The numerator of the self-energy on the rest states, 2(1 + x) (`dirac_algebra`). -/
def massWeight : List (Int × Int) := [(2, 1), (2, 1)]
/-- The transverse part of the polarization loop's trace is -8x(1 - x) (`dirac_traces`); with the -1 of the
fermion loop it screens, by 8x(1 - x). -/
def loopWeight : List (Int × Int) := [(0, 1), (8, 1), (-8, 1)]
/-- A loop with the measure d⁴k/(2π)⁴ and the charge e² = 4πα carries α/4π per e-fold of k², which is 1/2 in
units of α/π per e-fold of k. -/
def perEfold : Int × Int := (1, 2)
/-- Feynman's constant, the c of the paper's integral over the cloud, at the sharp covariant cut. -/
def feynmanC : Int × Int := (1, 4)

/-- The rational constants of the cloud, in units of α/π: the mass runs by 3/2 per e-fold, the (3α/2π) of the paper; the constant that a
count without its whole cloud lacks is (3/2)(1/4) = 3/8, the exponent of the paper's equation for m_mu/m_e; one Dirac loop screens the
charge by 2/3 per e-fold; and the running mass integrated over the running charge carries (3/2)/(2/3) = 9/4, the exponent of a whole cloud
in the Supplement. -/
theorem cloud_constants :
    gam 0 = beta ∧
    qeq (qmul perEfold (int01 massWeight)) (3, 2) = true ∧
    qeq (qmul (qmul perEfold (int01 massWeight)) feynmanC) (3, 8) = true ∧
    qeq (qmul perEfold (int01 loopWeight)) (2, 3) = true ∧
    qeq (qmul (qmul perEfold (int01 massWeight)) (qinv (qmul perEfold (int01 loopWeight)))) (9, 4) = true := by
  decide +kernel

/-- The log moments of Feynman's parameter, entered as their formulas (definitions, not derived here):
∫₀¹ Σ c_k x^k ln x dx = Σ c_k · (−1/(k + 1)²). -/
def int01Log (p : List (Int × Int)) : Int × Int :=
  ((List.range p.length).map (fun k => qmul (p.getD k (0, 1)) (-1, ((k : Int) + 1) * ((k : Int) + 1)))).foldl qadd (0, 1)
/-- The harmonic number H_n = Σ_{j=1}^{n} 1/j. -/
def harm (n : Nat) : Int × Int := ((List.range n).map (fun (j : Nat) => ((1 : Int), (j : Int) + 1))).foldl qadd (0, 1)
/-- Entered as its formula: ∫₀¹ Σ c_k x^k ln(1 − x) dx = Σ c_k · (−H_{k+1}/(k + 1)). -/
def int01Log1 (p : List (Int × Int)) : Int × Int :=
  ((List.range p.length).map (fun k => qmul (p.getD k (0, 1)) (qmul (-1, 1) (qmul (harm (k + 1)) (1, (k : Int) + 1))))).foldl qadd (0, 1)
/-- The mass constant in the Pauli–Villars form, ½⟨(1 + x)(ln(1 − x) − 2 ln x)⟩. -/
def massConst : Int × Int := qmul (1, 2) (qadd (int01Log1 [(1, 1), (1, 1)]) (qmul (-2, 1) (int01Log [(1, 1), (1, 1)])))
/-- The polarization constant, 6⟨x(1 − x) ln x(1 − x)⟩ = 12⟨(x − x²) ln x⟩ by x ↔ 1 − x. -/
def polConst : Int × Int := qmul (12, 1) (int01Log [(0, 1), (1, 1), (-1, 1)])

/-- The one-loop constants as averages over the share, with the log moments entered as their formulas: the mass's
3/8 in the Pauli–Villars form, whose ratio to 3/2 is `feynmanC` (that this form equals the sharp cut's is an equation of the
paper, not checked here), and the polarization's −5/3, symmetrized and not. -/
theorem share_constants :
    qeq massConst (3, 8) = true ∧
    qeq (qmul massConst (qinv (qmul perEfold (int01 massWeight)))) feynmanC = true ∧
    qeq polConst (-5, 3) = true ∧
    qeq (qmul (6, 1) (qadd (int01Log [(0, 1), (1, 1), (-1, 1)]) (int01Log1 [(0, 1), (1, 1), (-1, 1)]))) (-5, 3) = true := by
  decide +kernel

/-- A constant r + c·ζ(3), given as its rational part and its ζ(3) coefficient; ζ(3) itself is never evaluated. -/
def zAdd (a b : (Int × Int) × (Int × Int)) : (Int × Int) × (Int × Int) := (qadd a.1 b.1, qadd a.2 b.2)
def zScale (s : Int × Int) (a : (Int × Int) × (Int × Int)) : (Int × Int) × (Int × Int) := (qmul s a.1, qmul s a.2)
def zEq (a b : (Int × Int) × (Int × Int)) : Bool := qeq a.1 b.1 && qeq a.2 b.2

/-- Arithmetic only. The two-loop polarization's rational bookkeeping, on coefficients entered by definition from a calculation outside this
library: the ε⁻² parts of the vertex correction and the two self-energy insertions, −4/3 + 2/3 + 2/3, cancel; the ε⁻¹ parts with the mass
shift, −40/9 − 16/9 − 16/9 + 8, cancel; the one loop's (4/3, −20/9) in units of α/4π is (1/3, −5/9) in units of α/π; the PSLQ relation [−3,
−10, 48, 0] on (constant, 1, ζ(3), π²) makes the constant −10/3 + 16 ζ(3) in units of (α/4π)², no π² entering, and with the log coefficient
4 this is ¼ and −5/24 + ζ(3) in units of (α/π)². It does not check the integrals, the reduction by integration by parts, the PSLQ itself, or
the mass shift. -/
theorem twoloop_rationals :
    qeq (qadd (qadd (-4, 3) (2, 3)) (2, 3)) (0, 1) = true ∧
    qeq (qadd (qadd (qadd (-40, 9) (-16, 9)) (-16, 9)) (8, 1)) (0, 1) = true ∧
    qeq (qmul (1, 4) (4, 3)) (1, 3) = true ∧ qeq (qmul (1, 4) (-20, 9)) (-5, 9) = true ∧
    zEq (zAdd (zScale (-3, 1) ((-10, 3), (16, 1))) ((-10, 1), (48, 1))) ((0, 1), (0, 1)) = true ∧
    qeq (qmul (1, 16) (4, 1)) (1, 4) = true ∧
    zEq (zScale (1, 16) ((-10, 3), (16, 1))) ((-5, 24), (1, 1)) = true := by
  decide +kernel

/-! ## B6.1 Color on any body -/

/-- Color (Sec. S2, States): a free slot at a qutrit passes a pair. For a qutrit joined by one or two links to sites of dimension two to
four, `slotPasses` holds at the qutrit, so a network meeting Lemma "Coupling at the ends"'s condition has no free qutrit slot; and every
qutrit of networks E, M, and T ends three links, so none has a free slot. -/
theorem free_qutrit_slot_passes :
    [2, 3, 4].all (fun du => Network.slotPasses ⟨[3, du], [(0, 1)]⟩ 0) = true ∧
    [2, 3, 4].all (fun d1 => [2, 3, 4].all (fun d2 =>
      Network.slotPasses ⟨[3, d1, d2], [(0, 1), (0, 2)]⟩ 0)) = true ∧
    [networkE, networkM, networkT].all (fun w =>
      (List.range w.size).all (fun i => w.dim i != 3 || w.degree i == 3)) = true := by
  decide +kernel

/-! ## B7. The main theorem and the axiom report -/

/-- MAIN THEOREM. With the definitions of B1 and no hypothesis: the three networks obey the valence rule; taken from either of its two
docks, each has S₁ = 67, 963, or 3969; the count includes the whole cloud on E alone; the pair ket and its projector are unchanged by every
change of basis A ⊗ A⁻ᵀ of SL(2,ℂ), and the conjugate of a bra end reverses the boosts (Lemma "Lorentz group at a qubit end"); the space of
the measured ends of two docks has J² = 3/4, a rotation by 2π equal to -1, the exchange of the docks as its matrix β, and the Dirac algebra;
on each network the two docks' values of S₁ make a state at rest with ū u = u† u = 2 S₁² (Lemma "The count as a mass"); on any number of
docks a body exists exactly at a nonzero even number (Lemma "Two docks"); the three networks are bodies; on every filling of the core the
hubs whose labels one measurement's walk leaves open are those that dress S₁, and at network M, among rules for a draw that fix none, one,
or both of its labels, S₁ is the same from both docks only under the first, which agrees with the two measurements' joint fix (Lemma "The
measurement of a body"); a ququart at a corner meets Lemma "Coupling at the ends"'s condition exactly with three (2,4) links, and then has
one dock exactly when two of them are paired, a hub with its free (2,4) link bare or with a leaf, up to the order of its (2,4) links; on the
filled core the bodies are exactly the networks E, M, and T, up to a relabeling of their sites; with no rule on the docks of a piece, over
all 3375 ordered fillings of the core, a network is measured at two docks and carries one dark doublet, a dock on a dark link, exactly when
its corners are a dock, a hub, or a hub with a leaf and exactly one is a hub, the corners of E, M, and T, each of which carries one doublet
(Lemma "One doublet"); and on the core Lemma "Coupling at the ends"'s condition holds exactly when every corner is filled, so that among all
networks on the core that meet it the bodies are again E, M, and T. -/
theorem main :
    (networkE.valenceOk && networkM.valenceOk && networkT.valenceOk) = true ∧
    networkE.measuredDocks.map networkE.firstPower = [67, 67] ∧ networkM.measuredDocks.map networkM.firstPower = [963, 963] ∧
    networkT.measuredDocks.map networkT.firstPower = [3969, 3969] ∧
    (networkE.closed, networkM.closed, networkT.closed) = (true, false, false) ∧
    (List.range 6).all (fun a => Mat.mulG (onPair (slGen a)) omega2 == zeroCol) = true ∧
    (List.range 6).all (fun a => Mat.comm (onPair (slGen a)) proj2 == Mat.zeroG 4) = true ∧
    [0, 1, 2].all (fun k => atBra (slGen k) == slGen k && atBra (slGen (k + 3)) == Mat.scaleG (GI.neg GI.one) (slGen (k + 3))) = true ∧
    sumOver (fun k => Mat.mulG (twoJ k) (twoJ k)) = Mat.scaleG (GI.ofInt 3) (Mat.idG 4) ∧
    Mat.mulG rotPi rotPi = Mat.scaleG (GI.neg GI.one) (Mat.idG 4) ∧
    Mat.mulG beta beta = Mat.idG 4 ∧
    [0, 1, 2].all (fun k => Mat.comm beta (twoJ k) == Mat.zeroG 4 && Mat.acomm beta (twoK k) == Mat.zeroG 4) = true ∧
    [0, 1, 2, 3].all (fun μ => [0, 1, 2, 3].all (fun ν =>
      Mat.acomm (gam μ) (gam ν) == (if μ = ν then Mat.scaleG (GI.ofInt (2 * eta μ)) (Mat.idG 4) else Mat.zeroG 4))) = true ∧
    [networkE, networkM, networkT].all restMassOk = true ∧
    (∀ n, Body n ↔ 0 < n ∧ n % 2 = 0) ∧
    (Body networkE.measuredDocks.length ∧ Body networkM.measuredDocks.length ∧ Body networkT.measuredDocks.length) ∧
    fillings.all (fun p => (build p).measuredDocks.all (fun d => (build p).passUnpassed d == (build p).unpassed d)) = true ∧
    [0, 1, 2].all (fun k => ((networkM.measuredDocks.map (networkM.firstPowerTie k)).eraseDups.length == 1) == (k == 0)) = true ∧
    [networkE, networkM, networkT].all (fun w => w.measuredDocks.all (fun d => w.firstPowerTie 0 d == w.firstPower d)) = true ∧
    (legPatterns.filter consistent).all (fun legs =>
      (ququartPiece legs).lemma1Condition == (legs.length == 3)) = true ∧
    (legPatterns.filter (fun legs => consistent legs && legs.length == 3)).all (fun legs =>
      ((ququartPiece legs).dockCount == 3) == (legs.countP Beyond.isPair == 2)) = true ∧
    (legPatterns.filter (fun legs => consistent legs && legs.length == 3 && legs.countP Beyond.isPair == 2)).all
      (fun legs => legOrders.any (fun σ => relabels (legRelabel σ (ququartPiece legs).size) (ququartPiece legs)
        (build (if legs.contains .leaf then .hubLeaf else .hub, .dock, .dock)))) = true ∧
    (∀ p ∈ fillings, Body (build p).measuredDocks.length ↔
      ∃ g ∈ [1, 2, 3], ∃ perm : List Nat, relabels perm (build p) (generation g) = true) ∧
    cornerChoices.all doubletCheck = true ∧
    fillings.all (fun p => buildCorners (pieceCorner p.1) (pieceCorner p.2.1) (pieceCorner p.2.2) == build p) = true ∧
    [networkE, networkM, networkT].all (fun w => w.doublets == 1) = true ∧
    allFillings.all (fun p => (buildAny p).lemma1Condition == isFilled p) = true ∧
    (∀ p ∈ allFillings, (buildAny p).lemma1Condition = true →
      (Body (buildAny p).measuredDocks.length ↔
        ∃ g ∈ [1, 2, 3], ∃ perm : List Nat, relabels perm (buildAny p) (generation g) = true)) ∧
    atBra phaseGen = phaseGen ∧ Mat.acomm (Mat.kronG sZ I2) beta = Mat.zeroG 4 ∧
    Mat.mulG (gam 0) (Mat.mulG gam5 (gam 0)) = Mat.scaleG (GI.neg GI.one) gam5 ∧
    (∀ b : Nat → Nat → GI, Mat.comm (gen4 b) (twoJ 0) = Mat.zeroG 4 → Mat.comm (gen4 b) (twoJ 2) = Mat.zeroG 4 →
      Mat.comm (gen4 b) (twoK 2) = Mat.zeroG 4 → Mat.comm (gen4 b) beta = Mat.zeroG 4 →
      gen4 b = Mat.scaleG (b 0 0) (Mat.idG 4)) ∧
    (List.range 6).all (fun a => pairDefect (slGen a) (braLaw (slGen a)) I2 == Mat.zeroG 2) = true ∧
    pairDefect phaseGen (braLaw phaseGen) I2 = Mat.zeroG 2 ∧
    (List.range 6).all (fun a => conjM (braLaw (slGen a)) == atBra (slGen a)) = true ∧
    (∀ b : Nat → Nat → GI, pairDefect sX (braLaw sX) (gen2 b) = Mat.zeroG 2 →
      pairDefect sZ (braLaw sZ) (gen2 b) = Mat.zeroG 2 → gen2 b = Mat.scaleG (b 0 0) I2) ∧
    (∀ b : Nat → Nat → GI, pairDefect phaseGen phaseGen (gen2 b) = Mat.zeroG 2 → gen2 b = Mat.zeroG 2) ∧
    (∀ b : Nat → Nat → GI, pairDefect (braLaw phaseGen) (braLaw phaseGen) (gen2 b) = Mat.zeroG 2 → gen2 b = Mat.zeroG 2) := by
  have two : (networkE.measuredDocks.length, networkM.measuredDocks.length, networkT.measuredDocks.length) = (2, 2, 2) := by decide +kernel
  simp only [Prod.mk.injEq] at two
  refine ⟨by simp only [valence.1, valence.2.1, valence.2.2, Bool.and_self],
    by rw [measured_docks.1]; simp only [List.map_cons, List.map_nil, first_powers.1, first_powers.2.1],
    by rw [measured_docks.2.1]; simp only [List.map_cons, List.map_nil, first_powers.2.2.1, first_powers.2.2.2.1],
    by rw [measured_docks.2.2]; simp only [List.map_cons, List.map_nil, first_powers.2.2.2.2.1, first_powers.2.2.2.2.2],
    by rw [closure.1, closure.2.1, closure.2.2],
    pair_lorentz.1, pair_lorentz.2.1, pair_lorentz.2.2, spin_half,
    rotation_by_two_pi.2, rest_letter.1, rest_letter.2.1, dirac_algebra.1, rest_mass.1, body_iff_even,
    ⟨(body_iff _ (by omega)).mpr two.1, (body_iff _ (by omega)).mpr two.2.1, (body_iff _ (by omega)).mpr two.2.2⟩,
    dressing_by_passage.1, dressing_by_passage.2.1, dressing_by_passage.2.2,
    hub_forced.1, hub_forced.2.1, hub_forced.2.2, three_generations, one_doublet.2.1, one_doublet.2.2.1,
    one_doublet.2.2.2, lemma1_fills_the_core.2.1,
    generations_under_lemma1, charge_register.1, charge_register.2.2.2.2.2.1, charge_register.2.2.2.2.2.2.2,
    commutant_scalar, join_pairing.1, join_pairing.2.1, join_pairing.2.2.2.2.1, ket_bra_pairing_scalar,
    ket_ket_pairing_zero, bra_bra_pairing_zero⟩

end Leptons

end ChainTheory
