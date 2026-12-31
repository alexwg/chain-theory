import ChainTheory.Algebra

/- ChainTheory.Coupling: Part A, the coupling at zero transfer and the counts from its records.
   Checks Sec. S15 (Couplings, Theorem "Value") and Sec. S2 (States); its last sections, the counts of Secs. S17 and S22. -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part A. The coupling at zero transfer -/

/-!
What this part checks: that the definitions of A1 produce the closed form (79 + 48 sqrt 2 + 42 sqrt 3 + 3 sqrt 6) / 31104, with every count
computed and no number imported; and, in A2, A3, A5 and A6, the facts of the paper that support the definitions (the algebra of the link,
the records and their orthogonality, the selection of the link and its configuration, the commutant, and the join), each on objects defined
where it is stated. Section A8 adds, on the same definitions, the sum of k over the object's records (319), that sum times the outcomes of a
swap on a (3,3) string (2871), the space of the measured ends with the state held (36^3), and the gauge interpretation's units, the charged
unit's rival interpretations: this space less the generators of the basis changes no record fixes, counted at the held arm by the rank of a
Gram matrix (36^3 - 3 under the site rule, 36^3 - 11 per copy); and, in A9, the charged unit itself, 36^3 - 4^2, the same space less the
whole algebra of the two qubits that the stored outcome and the measurement at the weak dock fix together, by the rank of a Gram matrix;
what these rest on is stated at A8's and A9's heads.
Three definitions in A1 are clauses of the paper's definitions: X, the interchange of two measurements,
acts at the measured end (MEASUREMENT); Y, the interchange of the measured links, moves only the far qudits, the copies of the shared
qudit being one qudit (SHARED); and an interchange returns a record if it gives it back times its own sign (KNOWN). Nothing is posed.
What it does not check: that the definitions are the right physics; the theorems of the literature behind the measurement bound (cited in A5
as a named hypothesis); statements over the full unitary group; and that the number is a constant of nature, which the paper argues and no
statement here says (A8's head names the nucleon and v only to say what its counts rest on).
-/

namespace Coupling

/-! ## A1. The definitions

The main theorem depends on these definitions and the utilities of Part 0, and on nothing else. Each
definition carries the name of the clause of the paper it states.
-/

/-! ## A1.1 The postulate as a structure

*Everything, every boundary, and every change is made of entangled qudit pairs, distinguished and
weighted only by entanglement swaps, whose number, place, order, and ways all count. In the beginning, pairs had no place.* Here,
a world is finitely many such pairs that share some of their qudits. -/

/-- A world of the postulate: finitely many qudits, each with a finite dimension, and a finite list of
links. A link, or pair of the postulate, joins two distinct qudits in the maximally entangled state on
their common support (DISTILLING). -/
structure World where
  qudits : Nat
  dim    : Nat → Nat
  links  : List (Nat × Nat)

namespace World
/-- QUDIT: every qudit has dimension at least two; every link joins two distinct qudits; and no
two links join the same two qudits (a single copy of each link). -/
def wellFormed (w : World) : Bool :=
  (List.range w.qudits).all (fun q => decide (2 ≤ w.dim q)) &&
  w.links.all (fun l => l.1 != l.2 && decide (l.1 < w.qudits) && decide (l.2 < w.qudits)) &&
  allPairs (fun _ => true) (fun l m => !(l == m || (l.1 == m.2 && l.2 == m.1))) w.links
/-- The type of a link: the dimensions of its two ends. -/
def typeOf (w : World) (l : Nat × Nat) : Nat × Nat := (w.dim l.1, w.dim l.2)
/-- A link whose two ends have one dimension, of the type (d, d). -/
def isPair (w : World) (l : Nat × Nat) : Bool := w.dim l.1 == w.dim l.2
/-- The number of links at a qudit. -/
def valence (w : World) (q : Nat) : Nat := (w.links.filter (fun l => l.1 == q || l.2 == q)).length
/-- SHARED: a qudit at the end of two or more links. -/
def shared (w : World) (q : Nat) : Bool := decide (2 ≤ w.valence q)
end World

/-! ## A1.2 Distilling and measuring -/

/-- DISTILLING: the pair ket of a link of type (dA, dB), with coefficient one at the matched
directions (i, i) below the common support min(dA, dB) and zero elsewhere (unnormalized). -/
def pairKet (dA dB i j : Nat) : Int := if i = j ∧ i < min dA dB then 1 else 0

/-- MEASUREMENT: a measurement in the standard basis of end A. At basis vector i of A it steers the far end B to
row i of the coefficient matrix of the pair ket, by the transpose identity. -/
def steered (dA dB i : Nat) : List Int := (List.range dB).map (pairKet dA dB i)

/-- FIX: a measurement at end A fixes the far end B when the states it steers B into span B. -/
def fixesFar (dA dB : Nat) : Bool := rank ((List.range dA).map (steered dA dB)) == dB

/-- The end where the measurements of a link of type (dA, dB) are taken: the end whose measurements fix the
other. (A5 shows it is the end of larger dimension.) -/
def measuredEnd (dA dB : Nat) : Nat := if fixesFar dA dB then dA else dB
/-- The far end, opposite the measured end. -/
def farEnd (dA dB : Nat) : Nat := if fixesFar dA dB then dB else dA

/-! ## A1.3 The two-point configuration (definition of the computed quantity)

A two-point function has two operators on one state. The two operators are two measurements of the link; the state is one more link of the
same type at the same qudit, the unmeasured link. -/

/-- A two-point configuration in a world: a center and three distinct links at it, two measured and
one unmeasured, all of one type. -/
structure TwoPoint where
  center : Nat
  measured1  : Nat × Nat
  measured2  : Nat × Nat
  state  : Nat × Nat

/-- The conditions of the two-point definition, checked against a world. -/
def TwoPoint.valid (w : World) (t : TwoPoint) : Bool :=
  let ls := [t.measured1, t.measured2, t.state]
  w.wellFormed &&
  ls.all (fun l => w.links.contains l && l.1 == t.center) &&
  t.measured1 != t.measured2 && t.measured1 != t.state && t.measured2 != t.state &&
  ls.all (fun l => w.typeOf l == w.typeOf t.measured1) &&
  w.links.length == 3

/-- The readout-dimension rule: the space of the measured ends has the whole operator space (dA dB)^2 at each measured link and the
traceless part (dA^2 - 1)(dB^2 - 1) at the unmeasured link; its dimension is the product. This is the rule at the object, the only world the
file evaluates: there the unmeasured (2,3) link meets each measured link at the qutrit center in one direction, 2 + 2 - 3 = 1, a product
that passes no basis, so the measurements fix no end of it and it stays traceless. Where the transport path of one measured link covers an
end's support, as at a qubit center, the measurements fix that end and it is whole (Supplement, "Transport paths and what measurements
fix"). -/
def armDim (whole : Bool) (d1 d2 : Nat) : Nat :=
  if whole then (d1 * d2) * (d1 * d2) else (d1 * d1 - 1) * (d2 * d2 - 1)

/-- The dimension of the space of the measured ends: the product over the world's links of `armDim`, an arm whole where `fixed` holds, by a
measurement or by a stored outcome. -/
def registerDim (w : World) (fixed : Nat × Nat → Bool) : Nat :=
  (w.links.map (fun l => armDim (fixed l) (w.dim l.1) (w.dim l.2))).foldl (· * ·) 1

/-- The readout dimension of a two-point configuration, with its two measured arms fixed. -/
def readoutDim (w : World) (t : TwoPoint) : Nat :=
  registerDim w (fun l => l == t.measured1 || l == t.measured2)

/-! ## A1.4 Measured ends, observables, and records

A measurement can find an observable, an element of the real traceless basis of an end (the paper's Gell-Mann and Pauli matrices, up to
factors of i), at either end of its link, so there are four measured ends, numbered here as slots: slot 2r + e is measurement r (0 or 1)
at end e (0 the end where it is taken, 1 the far end). A product record has observables at two of the four and the identity at the others; a
commutator record is a single observable at the far end of one measurement minus its image at the far end of the other. (In the names below,
`letter` stands for an observable.) -/

/-- The real traceless basis at an end of dimension d: symmetric off-diagonal, antisymmetric
off-diagonal, and the diagonals diag(1, ..., 1, -k, 0, ..., 0). It has d^2 - 1 elements. -/
def tracelessBasis (d : Nat) : List (Mat Int) :=
  let pairs := (List.range d).flatMap (fun i => ((List.range d).filter (fun j => decide (i < j))).map (fun j => (i, j)))
  let sym := pairs.map (fun p => Mat.tabulate d d (fun a b =>
    if (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1) then 1 else 0))
  let anti := pairs.map (fun p => Mat.tabulate d d (fun a b =>
    if a = p.1 ∧ b = p.2 then 1 else if a = p.2 ∧ b = p.1 then -1 else 0))
  let diag := ((List.range d).filter (fun k => decide (1 ≤ k))).map (fun k => Mat.tabulate d d (fun a b =>
    if a = b ∧ a < k then 1 else if a = b ∧ a = k then -(k : Int) else 0))
  sym ++ anti ++ diag

/-- The end of a slot (0 measured end, 1 far end) and the dimension there. -/
def slotEnd (s : Nat) : Nat := s % 2
def slotDim (dA dB s : Nat) : Nat := if slotEnd s = 0 then dA else dB
def slotBasis (dA dB s : Nat) : List (Mat Int) := tracelessBasis (slotDim dA dB s)

/-- The interchange of the two measurements, on slots. -/
def exch (s : Nat) : Nat := (s + 2) % 4

/-- An assignment: the observable at each of the four slots, `none` for the identity and `some i` for element i of the basis. -/
abbrev Assign := List (Option Nat)

/-- A formal record: an integer combination of assignments. -/
abbrev Formal := List (Int × Assign)

/-- The observable at a slot. -/
def letterAt (a : Assign) (s : Nat) : Option Nat := a.getD s none
/-- The slots that carry an observable. -/
def letterSlots (a : Assign) : List Nat := (List.range 4).filter (fun s => (letterAt a s).isSome)
/-- The interchange of the two measurements on an assignment: slot s receives the observable of slot exch s. -/
def exchAssign (a : Assign) : Assign := (List.range 4).map (fun s => letterAt a (exch s))
/-- A numeric key ordering assignments (the observables' indices are below 99 at every end used here). -/
def letterCode : Option Nat → Nat
  | none => 0
  | some i => i + 1
def key (a : Assign) : Nat := (List.range 4).foldl (fun acc s => acc * 100 + letterCode (letterAt a s)) 0

/-- The two-slot products: one observable at each of two distinct slots. -/
def products (dA dB : Nat) : List Assign :=
  (List.range 4).flatMap (fun s1 => ((List.range 4).filter (fun s2 => decide (s1 < s2))).flatMap (fun s2 =>
    (List.range (slotBasis dA dB s1).length).flatMap (fun i1 =>
      (List.range (slotBasis dA dB s2).length).map (fun i2 =>
        (List.range 4).map (fun t => if t = s1 then some i1 else if t = s2 then some i2 else none)))))

/-- The coefficient of an assignment in a formal record. -/
def coeffOf (f : Formal) (a : Assign) : Int := (f.filter (fun t => t.2 == a)).foldl (fun s t => s + t.1) 0
/-- The parity of a record under the interchange of the measurements, taken from the record: +1 if the interchange fixes it, -1 if it
negates it, 0 otherwise. -/
def parity (f : Formal) : Int :=
  if f.all (fun t => eqZ (coeffOf f (exchAssign t.2)) t.1) then 1
  else if f.all (fun t => eqZ (coeffOf f (exchAssign t.2)) (-t.1)) then -1 else 0

/-- The Weyl commutation sign at an end of dimension d. With clock and shift operators X|j> = |j+1> and Z|j> = w^j |j> (w a primitive d-th
root, written z^2 for z a primitive 2d-th root), XZ = z^(-2) ZX at every j. The phase is a sign exactly when z^(-2) = z^d. -/
def weylPhaseExp (d j : Nat) : Nat := ((2 * j) + (2 * d) - (2 * ((j + 1) % d))) % (2 * d)
def weylIsSign (d : Nat) : Bool := (List.range d).all (fun j => weylPhaseExp d j == d)

/-- The coefficient of a traceless matrix on basis element k, if the pairing divides exactly. -/
def coeffOn (basis : List (Mat Int)) (m : Mat Int) (k : Nat) : Int :=
  Mat.pairZ (basis.getD k []) m / Mat.pairZ (basis.getD k []) (basis.getD k [])

/-- The commutator of far-end observables i and j placed at slot s (the far end of one measurement), expanded in the far-end basis. -/
def commAt (dA dB i j s : Nat) : Formal :=
  let b := slotBasis dA dB s
  let c := Mat.subZ (Mat.mulZ (b.getD i []) (b.getD j [])) (Mat.mulZ (b.getD j []) (b.getD i []))
  ((List.range b.length).filter (fun k => neZ (coeffOn b c k))).map (fun k =>
    (coeffOn b c k, (List.range 4).map (fun t => if t = s then some k else none)))

/-- The order sign of a commutator record at an end of dimension d: -1 where the Weyl phase is a sign. -/
def orderSign (d : Nat) : Int := if weylIsSign d then -1 else 1

/-- The candidates for commutator records for the pair of far-end observables i < j: the commutator at the far end of each measurement is a
further record of that measurement's qudit, and the interchange of the measurements carries one to the other (slot 1 to slot 3). The pair
spans two combinations, their sum and their difference. -/
def commutatorCandidates (dA dB i j : Nat) : List Formal :=
  let c1 := commAt dA dB i j 1
  let c3 := commAt dA dB i j 3
  [c1 ++ c3, c1 ++ c3.map (fun t => (-t.1, t.2))]

/-- Whether both observables of a product record sit at one end: then they are two measurements' observables at ends of one kind. -/
def sameEnd (f : Formal) : Bool := match f with
  | (_, a) :: _ => (match letterSlots a with | [s1, s2] => slotEnd s1 == slotEnd s2 | _ => false)
  | [] => false

/-- A record, with what the two interchanges need: its form; its own sign (+1 for a product, whose two observables sit at distinct slots and
commute; the order sign for a commutator record); and, when it has two observables at ends of one kind, the record with those two
measurements interchanged. -/
structure Rec where
  form  : Formal
  sign  : Int
  measurements : Option Formal

/-- The commutator records (`commutatorRecs`): where the Weyl phase at the far end is a sign, the combinations of the two commutators on
which the interchange of the measurements gives the order sign. These are the differences, odd under the interchange; the sums give +1 and
are not commutator records. Each has two observables at ends of one kind, the two qubit measurements it orders; interchanging them gives the
same combination built from the observables in the other order. -/
def commutatorRecs (dA dB : Nat) : List Rec :=
  if weylIsSign dB then
    let nb := (slotBasis dA dB 1).length
    (List.range nb).flatMap (fun i => ((List.range nb).filter (fun j => decide (i < j))).flatMap (fun j =>
      ((commutatorCandidates dA dB i j).zip (commutatorCandidates dA dB j i)).filterMap (fun fg =>
        if eqZ (parity fg.1) (orderSign dB) then some ⟨fg.1, orderSign dB, some fg.2⟩ else none)))
  else []
def commutatorRecords (dA dB : Nat) : List Formal := (commutatorRecs dA dB).map Rec.form

/-- KNOWN, "jointly": the product records span the joint record space of the two measurements, all two-slot products. KNOWN, "under every
interchange of its measurements": the readout is invariant under the interchange of the measurements, so the records are the eigenbasis of
the interchange, both eigenvalues kept (sums and differences of each product with its image, and the products that it fixes). KNOWN, its
consequence for two measurements (an interchange done twice is no interchange, so the phase it returns must be a sign): two measurements of
one qudit that commute only up to a sign fix a further record, with their order as its sign; these are `commutatorRecs`, the paper's
commutator records, three at the qubit. A product whose two observables sit at one end has two measurements' observables at ends of one
kind; interchanging those two measurements moves each observable to the other measurement's slot at the same end. -/
def recs (dA dB : Nat) : List Rec :=
  let ps := products dA dB
  let mk (f : Formal) : Rec :=
    ⟨f, 1, if sameEnd f then some (f.map (fun u => (u.1, exchAssign u.2))) else none⟩
  let fixedP := (ps.filter (fun p => exchAssign p == p)).map (fun p => mk [(1, p)])
  let reps := ps.filter (fun p => decide (key p < key (exchAssign p)))
  let odd := reps.map (fun p => mk [(1, p), (-1, exchAssign p)])
  let even := reps.map (fun p => mk [(1, p), (1, exchAssign p)])
  odd ++ even ++ fixedP ++ commutatorRecs dA dB
/-- The records as formal combinations. -/
def records (dA dB : Nat) : List Formal := (recs dA dB).map Rec.form

/-! ## A1.5 The two interchanges

X INTERCHANGES TWO MEASUREMENTS: it acts on a record with two observables at ends of one kind by interchanging those two
measurements. Y INTERCHANGES THE TWO MEASURED LINKS: as a map on qudits it carries each end of one measured link to
the same end of the other, so it leaves the shared center in place and interchanges the two far qudits; it acts on a record that it moves,
changing the qudits the record occupies. An interchange RETURNS a record if it gives the record back times its own sign (`survives`; KNOWN:
the record is then fixed, up to the sign that it carries; the commutator records carry the order sign). -/

/-- The qudit at slot s of a two-point configuration: the measured end of both measurements is the shared center
(slot end 0; the end rule makes the center the measured end); the far end of measurement r is the far qudit of
its link. -/
def slotQudit (t : TwoPoint) (s : Nat) : Nat :=
  if slotEnd s = 0 then t.center else if s / 2 = 0 then t.measured1.2 else t.measured2.2

/-- The interchange of the two measured links as a map on qudits: each end of one measured link goes to the same end of the other. The two
measured links share their first end, the center, which it therefore fixes. -/
def linkExchange (t : TwoPoint) (q : Nat) : Nat :=
  if q = t.measured1.2 then t.measured2.2 else if q = t.measured2.2 then t.measured1.2
  else if q = t.measured1.1 then t.measured2.1 else if q = t.measured2.1 then t.measured1.1 else q

/-- The qudits an assignment occupies. -/
def occupies (t : TwoPoint) (a : Assign) : List Nat := (letterSlots a).map (slotQudit t)
def sameSet (xs ys : List Nat) : Bool := xs.all (fun x => ys.contains x) && ys.all (fun y => xs.contains y)

/-- Whether the interchange of the measured links moves a record: it changes the qudits the record occupies. -/
def moved (t : TwoPoint) (f : Formal) : Bool := match f with
  | (_, a) :: _ => !(sameSet ((occupies t a).map (linkExchange t)) (occupies t a))
  | [] => false

/-- Two formal records are equal as combinations. -/
def sameForm (f g : Formal) : Bool :=
  f.all (fun u => eqZ (coeffOf g u.2) u.1) && g.all (fun u => eqZ (coeffOf f u.2) u.1)

/-- An interchange returns a record: it gives the record back times its own sign. -/
def survives (r : Rec) (image : Option Formal) : Bool :=
  match image with
  | some g => sameForm g (r.form.map (fun u => (r.sign * u.1, u.2)))
  | none => false

/-- X, the interchange of two measurements: -1 where it returns the record. -/
def sigX (r : Rec) : Int := if survives r r.measurements then -1 else 1
/-- Y, the interchange of the measured links (on slots, `exchAssign`), where it moves the record: -1 where it returns the record. -/
def sigY (t : TwoPoint) (r : Rec) : Int :=
  if survives r (if moved t r.form then some (r.form.map (fun u => (u.1, exchAssign u.2))) else none)
  then -1 else 1

/-! ## A1.6 The weight law

A record that an interchange acting at an end of dimension d returns carries the factor d in k (sqrt d in its weight), and the factors of
the interchanges that return it multiply.
X acts where the measurements are taken: a measurement is a swap at its own end, which passes its basis along the
pair to the far end (MEASUREMENT), so interchanging two measurements is an interchange of swaps at the measured end, wherever
their observables sit. Y moves only the far qudits: the interchange of the measured links leaves the shared
center in place, its copies being one qudit (SHARED). -/

/-- The end at which X acts: the measured end. -/
def wX (dA dB : Nat) : Nat := measuredEnd dA dB
/-- The factor of Y at a record: the product, over the two ends, of the dimension of the end wherever the record has an observable on a
qudit that the interchange of the measured links moves. -/
def wY (w : World) (t : TwoPoint) (r : Rec) : Nat :=
  let a := (r.form.headD (0, [])).2
  let at_ (e : Nat) : Nat :=
    match (letterSlots a).filter (fun s => slotEnd s == e && linkExchange t (slotQudit t s) != slotQudit t s) with
    | s :: _ => w.dim (slotQudit t s)
    | [] => 1
  at_ 0 * at_ 1

/-- The squared weight of a record: the product of the factors of the interchanges that return it. -/
def kOf (x : Nat) (w : World) (t : TwoPoint) (r : Rec) : Nat :=
  (if eqZ (sigX r) (-1) then x else 1) * (if eqZ (sigY t r) (-1) then wY w t r else 1)

/-! ## A1.7 The normalized readout (definition of the computed quantity)

A record enters with weight sqrt k: a record has the two operators of the two-point function as two observables, and its weight is its
matrix element over the matched directions; k itself would be the record composed with its adjoint, four observables, the uninterrupted
measurement. The dressed operator carries the weight on the direction of each record and vanishes on the directions no measurement fixes;
the bare operator is the identity of the readout space. The readout is the normalized trace: the sum of the weights over the dimension of
the readout space.

The value is returned as an exact element: a list of (radicand, integer coefficient), meaning sum of coefficient * sqrt(radicand), over the
readout dimension. -/

/-- Add one occurrence of sqrt k to a list of (radicand, coefficient). -/
def addRoot (k : Nat) : List (Nat × Int) → List (Nat × Int)
  | [] => [(k, 1)]
  | (r, c) :: rest => if r = k then (r, c + 1) :: rest
                      else if k < r then (k, 1) :: (r, c) :: rest
                      else (r, c) :: addRoot k rest

/-- The readout of a two-point configuration, as two numbers: the trace of the dressed operator, which on the record directions is the sum
over records of sqrt k (as radicands with coefficients), and the readout dimension, the trace of the bare operator. The file computes these
two numbers; it does not build the readout space itself. The slots are oriented by the end rule: slot end 0 is the end where the
measurements are taken. -/
def readout (w : World) (t : TwoPoint) : List (Nat × Int) × Nat :=
  let dc := w.dim t.center
  let df := w.dim t.measured1.2
  let dA := measuredEnd dc df
  let dB := farEnd dc df
  ((recs dA dB).foldl (fun acc r => addRoot (kOf (wX dc df) w t r) acc) [], readoutDim w t)

/-! ## A1.8 The object

A qutrit (qudit 0) shared by three links to three qubits (qudits 1, 2, 3): the links to qubits 1 and
2 are measured, the link to qubit 3 is the unmeasured state. -/

def objectWorld : World where
  qudits := 4
  dim := fun q => if q = 0 then 3 else 2
  links := [(0, 1), (0, 2), (0, 3)]

def objectTwoPoint : TwoPoint where
  center := 0
  measured1 := (0, 1)
  measured2 := (0, 2)
  state := (0, 3)

/-! ## A1.9 Definitions used only to select the link (A5)

None of these enters the value of A4. -/

/-- READERS (the Supplement's "Remark: the readers", an internal argument for the bound, not the route the paper uses): the
readers are the two smallest qudits, of dimensions 2 and 3. -/
def readers : List Nat := [2, 3]
/-- A reader of dimension r spans an end of dimension e when its measurements fix it, which happens exactly
when e ≤ r (`fixesFar_iff_le` checks this against `fixesFar`). -/
def spansEnd (r e : Nat) : Prop := e ≤ r
/-- A type is spanned by the readers when each of its ends is spanned by a reader: the first half of
the remark. Under it every type with an end of dimension 4 or more is dark, and (3,3) is spanned. -/
def measurable (d1 d2 : Nat) : Prop := (∃ r ∈ readers, spansEnd r d1) ∧ (∃ r ∈ readers, spansEnd r d2)

/-- The second half of the remark. A measurement reaches its far end by the transpose identity, under which the far end transforms by the
complex conjugate of a gauge transformation. The far end holds the passed basis as a basis of its own when a gauge transformation there
undoes that conjugation. At a qubit sigma_y does (`qubit_absorbs_conjugation`); at a qutrit no unitary does, since the defining
representation of SU(3) is inequivalent to its conjugate (`qutrit_conjugation_obstruction` gives the trace obstruction on the group of gauge
transformations). The file checks these two facts on the finite groups G_d; the definition records their outcome. Ends of dimension 4 or
more are excluded by the readers anyway. -/
def absorbsConjugation (d : Nat) : Prop := d = 2

/-- A type (a, b) is measured through its end a when a reader spans a, the measurement there fixes the far end b
(b ≤ a, the end rule's computation), and b absorbs the conjugation. -/
def measurableThrough (a b : Nat) : Prop := (∃ r ∈ readers, spansEnd r a) ∧ b ≤ a ∧ absorbsConjugation b
/-- A type is measurable by the readers when it is measured through one of its ends. -/
def measurableByReaders (d1 d2 : Nat) : Prop := measurableThrough d1 d2 ∨ measurableThrough d2 d1

/-- THE MEASUREMENT BOUND, as a hypothesis on a measurability predicate: a type of dimensions d1, d2 ≥ 2 is
measurable iff d1 d2 ≤ 6. It cites the literature. The paper defines a type as measurable when every positive
map between the operator algebras of its ends is decomposable, since to fix is to determine with certainty, and
certainty leaves no consistent relation between the ends open, and by Størmer (Acta Math. 110, 233, 1963), Woronowicz
(Rep. Math. Phys. 10, 165, 1976) and Choi (Linear Algebra Appl. 12, 95, 1975) that holds exactly when
d1 d2 ≤ 6. Those theorems are not formalized here: the bound is their numerical form, carried as a named
hypothesis and used only in the selection theorems. -/
def MeasurementBound (Measurable : Nat → Nat → Prop) : Prop :=
  ∀ d1 d2, 2 ≤ d1 → 2 ≤ d2 → (Measurable d1 d2 ↔ d1 * d2 ≤ 6)

/-- Condition (c), the unit of the charge: the readout fixes the unit of the conserved charge on the link only through a central element
acting there as a nonzero scalar, and the central generator acts on the link as i (d2 - d1), nonzero exactly when d1 ≠ d2
(`acting_charge`). -/
def actingCharge (d1 d2 : Nat) : Prop := d1 ≠ d2

/-- A configuration: a shared center of dimension `center` with arms, each a link to a far end of
dimension `far`, measured or unmeasured. -/
structure Arm where
  far : Nat
  measured : Bool
deriving DecidableEq
structure Config where
  center : Nat
  arms : List Arm
deriving DecidableEq
/-- The configuration of a two-point configuration in a world: its center and its three arms. -/
def configOf (w : World) (t : TwoPoint) : Config :=
  ⟨w.dim t.center, [t.measured1, t.measured2, t.state].map (fun l => ⟨w.dim l.2, l == t.measured1 || l == t.measured2⟩)⟩
/-- The two-point definition on configurations: three arms of one type, exactly two of them measured. -/
def Config.twoPoint (c : Config) : Prop :=
  c.arms.length = 3 ∧ (c.arms.filter (·.measured)).length = 2 ∧ ∀ a ∈ c.arms, ∀ b ∈ c.arms, a.far = b.far
/-- The end rule on configurations: the measurements are taken at the center and fix each measured arm's far
end. -/
def Config.endRule (c : Config) : Prop := ∀ a ∈ c.arms, a.measured = true → fixesFar c.center a.far = true

/-! ## A2. The algebra of the link

The gauge algebra of the (2,3) link: block-diagonal traceless anti-Hermitian operators on C^2 (+) C^3, with indices 0, 1 at the qubit and 2,
3, 4 at the qutrit. It acts on the six-dimensional link, indexed by qubit direction times three plus qutrit direction, as X1 (x) 1 + 1 (x)
X2. -/

section Algebra
open Mat

def E5 (a b : Nat) : Mat GI := tabulate 5 5 (fun i j => if i = a ∧ j = b then GI.one else GI.zero)
def gAnti (a b : Nat) : Mat GI := subG (E5 a b) (E5 b a)
def gSym (a b : Nat) : Mat GI := scaleG GI.I (addG (E5 a b) (E5 b a))
def gDiag (a b : Nat) : Mat GI := scaleG GI.I (subG (E5 a a) (E5 b b))
/-- Q = i diag(3, 3; -2, -2, -2). -/
def Q : Mat GI := tabulate 5 5 (fun i j => if i = j then (if i < 2 then ⟨0, 3⟩ else ⟨0, -2⟩) else GI.zero)
/-- The twelve generators: su(2), su(3), and the center Q. -/
def gens : List (Mat GI) :=
  [gAnti 0 1, gSym 0 1, gDiag 0 1,
   gAnti 2 3, gAnti 2 4, gAnti 3 4, gSym 2 3, gSym 2 4, gSym 3 4, gDiag 2 3, gDiag 3 4, Q]

/-- The qubit block and the qutrit block of a 5 x 5 matrix. -/
def block2 (x : Mat GI) : Mat GI := tabulate 2 2 (fun i j => get GI.zero x i j)
def block3 (x : Mat GI) : Mat GI := tabulate 3 3 (fun i j => get GI.zero x (i + 2) (j + 2))
/-- The action on the link: X1 (x) 1 + 1 (x) X2. -/
def onLink (x : Mat GI) : Mat GI := addG (kronG (block2 x) (idG 3)) (kronG (idG 2) (block3 x))
/-- The uniform pair ket of the link: matched directions (0,0) and (1,1). -/
def ket : List GI := [GI.one, GI.zero, GI.zero, GI.zero, GI.one, GI.zero]

/-- Q acts on the whole link as i times the identity. -/
theorem Q_on_link : onLink Q = scaleG GI.I (idG 6) := by decide +kernel

/-- Q is central: it commutes with all twelve generators. -/
theorem Q_central : gens.all (fun g => isZeroG (commG Q g)) = true := by decide +kernel

/-- Real coordinates of a vector of Gaussian integers. -/
def realCoords (v : List GI) : List Int := v.flatMap (fun z => [z.re, z.im])

/-- The twelve generators are independent. -/
theorem generators_independent : rank (gens.map (fun g => realCoords (g.flatMap id))) = 12 := by
  decide +kernel

/-- The center is one-dimensional: the map from the span of the generators to their brackets with
all twelve generators has rank eleven, so its kernel, the center, is the line of Q. -/
theorem center_one_dimensional :
    rank (gens.map (fun g => gens.flatMap (fun h => realCoords ((commG g h).flatMap id)))) = 11 := by
  decide +kernel

/-- Q = 6 i Y with Y = diag(1/2, 1/2; -1/3, -1/3, -1/3), the hypercharge of the SU(5) embedding. -/
def sixY : Mat GI := tabulate 5 5 (fun i j => if i = j then (if i < 2 then GI.ofInt 3 else GI.ofInt (-2)) else GI.zero)
theorem Q_is_six_i_Y : Q = scaleG GI.I sixY := by decide +kernel

/-- The action of the twelve generators on the pair ket has rank eight, so the stabilizer of the
pair ket has dimension four. -/
theorem action_rank : rank (gens.map (fun g => realCoords (applyG (onLink g) ket))) = 8 := by decide +kernel

/-- Four elements annihilating the pair ket: the diagonal su(2) (e1 + e4, e2 - e7, e3 - e10) and
the unbroken generator U = i diag(1, 1; -1, -1, 0). -/
def U : Mat GI := tabulate 5 5 (fun i j => if i = j then (if i < 2 then GI.I else if i < 4 then ⟨0, -1⟩ else GI.zero) else GI.zero)
def stab : List (Mat GI) := [addG (gAnti 0 1) (gAnti 2 3), subG (gSym 0 1) (gSym 2 3), subG (gDiag 0 1) (gDiag 2 3), U]
theorem stab_annihilates : stab.all (fun x => (applyG (onLink x) ket).all (· == GI.zero)) = true := by decide +kernel
theorem stab_independent : rank (stab.map (fun x => realCoords (x.flatMap id))) = 4 := by decide +kernel
/-- U commutes with the diagonal su(2): the stabilizer is su(2) (+) u(1), with center the line of U. -/
theorem U_central_in_stab : stab.all (fun x => isZeroG (commG U x)) = true := by decide +kernel
/-- The center of the stabilizer is one-dimensional: brackets within the stabilizer have rank three. -/
theorem stab_center_one_dimensional :
    rank (stab.map (fun x => stab.flatMap (fun y => realCoords ((commG x y).flatMap id)))) = 3 := by
  decide +kernel
/-- Q gives i on the pair ket, U gives zero. -/
theorem Q_on_ket : applyG (onLink Q) ket = ket.map (GI.mul GI.I) := by decide +kernel

/-- The unit of the charge: Q acts on the link as a scalar s = i (computed). Its left action on the readout space, built from operator
spaces of the link, is then s times the identity, and the trace form B(Q, Q) = -tr(s s 1)/dim R is -s^2, which is computed here to be 1. The
trace over the readout space is not built. -/
def scalarOn (m : Mat GI) : Option GI :=
  let s := get GI.zero m 0 0
  if m == scaleG s (idG m.length) then some s else none
theorem unit_of_the_count : (scalarOn (onLink Q)).map (fun s => GI.neg (GI.mul s s)) = some GI.one := by
  decide +kernel

/-- The acting charge i(d2 - d1) is nonzero exactly at unequal ends (integer arithmetic; the action
of Q itself is computed at (2,3) in `Q_on_link`). -/
theorem acting_charge (d1 d2 : Nat) : ((d2 : Int) - d1 ≠ 0) ↔ d1 ≠ d2 := by omega

end Algebra

/-! ## A3. The records and the eigenspaces of the two interchanges -/

/-- The traceless bases have d^2 - 1 elements: 8 at the qutrit, 3 at the qubit. -/
theorem basis_sizes : (tracelessBasis 3).length = 8 ∧ (tracelessBasis 2).length = 3 := by decide +kernel

/-- The basis at each end is orthogonal under the trace pairing, and no element pairs to zero with
itself. -/
def orthogonalBasis (d : Nat) : Bool :=
  let b := tracelessBasis d
  (List.range b.length).all (fun i => (List.range b.length).all (fun j =>
    if i = j then neZ (Mat.pairZ (b.getD i []) (b.getD j [])) else eqZ (Mat.pairZ (b.getD i []) (b.getD j [])) 0))
theorem bases_orthogonal : orthogonalBasis 3 = true ∧ orthogonalBasis 2 = true := by decide +kernel

/-- Anticommutation: the Weyl commutation phase is a sign at the qubit and not at the qutrit, so the
commutator records arise only at the qubit. -/
theorem weyl_sign : weylIsSign 2 = true ∧ weylIsSign 3 = false := by decide +kernel

/-- Each commutator of two qubit observables is a single qubit observable, up to a factor: its expansion reconstructs it exactly. -/
def commExact (i j : Nat) : Bool :=
  let b := tracelessBasis 2
  let c := Mat.subZ (Mat.mulZ (b.getD i []) (b.getD j [])) (Mat.mulZ (b.getD j []) (b.getD i []))
  let f := commAt 3 2 i j 1
  f.length == 1 &&
  f.all (fun t => decide (Mat.scaleZ t.1 (b.getD ((letterAt t.2 1).getD 0) []) = c))
theorem commutators_single : (commExact 0 1 && commExact 0 2 && commExact 1 2) = true := by decide +kernel

/-- The commutator records at the qutrit--qubit link: of the six combinations of the commutators at the two measured qubits, exactly three
give the order sign under the interchange of the measurements; they are the differences, odd under the interchange, and the three sums are
even. -/
theorem commutator_records :
    (commutatorRecords 3 2).length = 3 ∧
    (commutatorRecords 3 2).all (fun f => eqZ (parity f) (-1)) = true ∧
    (commutatorRecords 3 2).all (fun f => (letterSlots (f.headD (0, [])).2).length == 1) = true ∧
    ([(0, 1), (0, 2), (1, 2)].all (fun p => eqZ (parity ((commutatorCandidates 3 2 p.1 p.2).headD [])) 1)) = true := by
  decide +kernel

/-- Every one of the 172 records is an eigenvector of the interchange of the measurements. -/
theorem records_exchange_eigenbasis : (records 3 2).all (fun f => neZ (parity f)) = true := by decide +kernel

/-- The record counts: 169 two-slot products, and 172 records with the three commutators. -/
theorem product_count : (products 3 2).length = 169 := by decide +kernel
theorem record_count : (records 3 2).length = 172 := by decide +kernel

/-- The trace pairing at one slot, from the matrices: the identity pairs to the end dimension, an observable to the identity pairs to zero
(tracelessness), two observables to the trace pairing tr(A^T B). -/
def slotPair (dA dB s : Nat) (x y : Option Nat) : Int :=
  match x, y with
  | none, none => slotDim dA dB s
  | some i, some j => Mat.pairZ ((slotBasis dA dB s).getD i []) ((slotBasis dA dB s).getD j [])
  | _, _ => 0
/-- The squared norm of an observable of the basis at an end of dimension d: 2 for each off-diagonal observable, k(k+1) for the diagonal
observable diag(1, ..., 1, -k). -/
def letterNorm (d i : Nat) : Int :=
  if i < d * (d - 1) then 2 else ((i - d * (d - 1) + 1 : Nat) : Int) * ((i - d * (d - 1) + 2 : Nat) : Int)
/-- The same pairing written as a table: zero off the diagonal, the squared norms on it. -/
def slotTable (dA dB s : Nat) (x y : Option Nat) : Int :=
  if x = y then (match x with | none => (slotDim dA dB s : Int) | some i => letterNorm (slotDim dA dB s) i) else 0
/-- The observables that can sit at slot s: the identity (none) and the basis indices. -/
def slotLetters (dA dB s : Nat) : List (Option Nat) := none :: (List.range (slotBasis dA dB s).length).map some

/-- The table is the matrix trace pairing at every pair of observables at every slot (the bases are orthogonal and traceless). -/
theorem slot_table_agrees :
    (List.range 4).all (fun s => (slotLetters 3 2 s).all (fun x => (slotLetters 3 2 s).all (fun y =>
      eqZ (slotTable 3 2 s x y) (slotPair 3 2 s x y)))) = true := by decide +kernel

/-- Every observable of every record is an observable of its slot. -/
theorem record_letters_in_range :
    (records 3 2).all (fun f => f.all (fun t => (List.range 4).all (fun s =>
      (slotLetters 3 2 s).contains (letterAt t.2 s)))) = true := by decide +kernel

/-- The trace pairing of observable assignments: on the tensor product of the slots it is the product of the slot pairings. The pairing of
formal records is its bilinear extension. -/
def assignPair (dA dB : Nat) (a b : Assign) : Int :=
  ((List.range 4).map (fun s => slotTable dA dB s (letterAt a s) (letterAt b s))).foldl (· * ·) 1
def recordPair (dA dB : Nat) (f g : Formal) : Int :=
  (f.flatMap (fun t => g.map (fun u => t.1 * u.1 * assignPair dA dB t.2 u.2))).foldl (· + ·) 0

/-- Every pair with one element from each list satisfies `p`. -/
def cross {α : Type} (p : α → α → Bool) (xs ys : List α) : Bool := xs.all (fun x => ys.all (p x))

theorem allPairs_append {α : Type} (q : α → Bool) (p : α → α → Bool) (xs ys : List α) :
    allPairs q p (xs ++ ys) = (allPairs q p xs && allPairs q p ys && cross p xs ys) := by
  induction xs with
  | nil => simp [allPairs, cross]
  | cons x xs ih =>
    simp only [List.cons_append, allPairs, ih, cross, List.all_append, List.all_cons]
    cases q x <;> cases xs.all (p x) <;> cases ys.all (p x) <;> cases allPairs q p xs <;>
      cases allPairs q p ys <;> cases xs.all (fun x => ys.all (p x)) <;> rfl

theorem cross_append_left {α : Type} (p : α → α → Bool) (xs xs' ys : List α) :
    cross p (xs ++ xs') ys = (cross p xs ys && cross p xs' ys) := by simp [cross, List.all_append]
theorem cross_append_right {α : Type} (p : α → α → Bool) (xs ys ys' : List α) :
    cross p xs (ys ++ ys') = (cross p xs ys && cross p xs ys') := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [cross, List.all_cons, List.all_append] at ih ⊢
    rw [ih]
    cases ys.all (p x) <;> cases ys'.all (p x) <;> cases xs.all (fun x => ys.all (p x)) <;>
      cases xs.all (fun x => ys'.all (p x)) <;> rfl

/-- The record pairing as the two predicates of the orthogonality check. -/
def nonNull (f : Formal) : Bool := neZ (recordPair 3 2 f f)
def orthogonal (f g : Formal) : Bool := eqZ (recordPair 3 2 f g) 0
/-- The records in four blocks of 43, for a kernel check in pieces. -/
def block (k : Nat) : List Formal := ((records 3 2).drop (43 * k)).take 43
theorem records_blocks : records 3 2 = (block 0 ++ block 1) ++ (block 2 ++ block 3) := by decide +kernel

theorem orth00 : allPairs nonNull orthogonal (block 0) = true := by decide +kernel
theorem orth11 : allPairs nonNull orthogonal (block 1) = true := by decide +kernel
theorem orth22 : allPairs nonNull orthogonal (block 2) = true := by decide +kernel
theorem orth33 : allPairs nonNull orthogonal (block 3) = true := by decide +kernel
theorem orth01 : cross orthogonal (block 0) (block 1) = true := by decide +kernel
theorem orth23 : cross orthogonal (block 2) (block 3) = true := by decide +kernel
theorem orth02 : cross orthogonal (block 0) (block 2) = true := by decide +kernel
theorem orth03 : cross orthogonal (block 0) (block 3) = true := by decide +kernel
theorem orth12 : cross orthogonal (block 1) (block 2) = true := by decide +kernel
theorem orth13 : cross orthogonal (block 1) (block 3) = true := by decide +kernel

/-- The 172 records are mutually orthogonal under the trace pairing and none is null, so they are
172 independent directions. (The pairing is symmetric, so each unordered pair is checked once.) -/
theorem records_orthogonal : allPairs nonNull orthogonal (records 3 2) = true := by
  rw [records_blocks, allPairs_append, allPairs_append, allPairs_append, cross_append_left,
    cross_append_right, cross_append_right, orth00, orth11, orth22, orth33, orth01, orth23,
    orth02, orth03, orth12, orth13]
  rfl

/-- The eigenspaces of the two interchanges: (+,+) 79, (+,-) 48, (-,+) 42, (-,-) 3. -/
def sectorCount (t : TwoPoint) (rs : List Rec) (x y : Int) : Nat :=
  (rs.filter (fun r => eqZ (sigX r) x && eqZ (sigY t r) y)).length
theorem sectors :
    sectorCount objectTwoPoint (recs 3 2) 1 1 = 79 ∧ sectorCount objectTwoPoint (recs 3 2) 1 (-1) = 48 ∧
    sectorCount objectTwoPoint (recs 3 2) (-1) 1 = 42 ∧ sectorCount objectTwoPoint (recs 3 2) (-1) (-1) = 3 := by
  decide +kernel

/-- The sizes of the eigenspaces agree with the polynomials of Lemma "The sizes of the eigenspaces" evaluated at a = 8, b = 3 (a check at
that point, not a polynomial identity). -/
theorem sector_polynomials :
    let a := (tracelessBasis 3).length
    let b := (tracelessBasis 2).length
    2 * sectorCount objectTwoPoint (recs 3 2) 1 1 = a * a - a + b * b - b + 4 * a * b ∧
    sectorCount objectTwoPoint (recs 3 2) 1 (-1) = 2 * a * b ∧
    2 * sectorCount objectTwoPoint (recs 3 2) (-1) 1 = a * a + a + b * b + b ∧
    2 * sectorCount objectTwoPoint (recs 3 2) (-1) (-1) = b * (b - 1) := by decide +kernel

/-- The pairing description of the two interchanges (Sec. S15, Couplings): X takes minus the parity at records whose two observables sit at
one end, Y at records with one observable at each end, and both give the order sign at the commutator records, each of a single
observable. -/
def degree (f : Formal) : Nat := match f with | (_, a) :: _ => (letterSlots a).length | [] => 0
def pairingX (dB : Nat) (f : Formal) : Int :=
  if degree f = 1 then orderSign dB else if sameEnd f then -parity f else 1
def pairingY (dB : Nat) (f : Formal) : Int :=
  if degree f = 1 then orderSign dB else if sameEnd f then 1 else -parity f

/-- The two interchanges, defined as the interchange of two measurements and the interchange of the measured links with return up to the
record's own sign, agree with the pairing description at every one of the 172 records of the object. -/
theorem exchanges_agree_with_pairings :
    (recs 3 2).all (fun r => eqZ (sigX r) (pairingX 2 r.form) &&
      eqZ (sigY objectTwoPoint r) (pairingY 2 r.form)) = true := by decide +kernel

/-- Which records each interchange acts on: X on the 73 + 3 records with two measurements' observables at ends of one kind (both slots at
one end, and the commutator records); Y on the 96 + 3 records the interchange of the measured links moves (one slot at each end, and the
commutator records). -/
theorem exchange_domains :
    ((recs 3 2).filter (fun r => r.measurements.isSome)).length = 76 ∧
    ((recs 3 2).filter (fun r => moved objectTwoPoint r.form)).length = 99 := by decide +kernel

/-! ## A4. The value -/

/-- The end rule: at the qutrit--qubit link, measurements at the qutrit end fix the qubit, and measurements at the
qubit end do not fix the qutrit (the third direction is fixed by no measurement). -/
theorem end_rule : fixesFar 3 2 = true ∧ fixesFar 2 3 = false := by decide +kernel

/-- The weight law at the object: X acts at the qutrit (3); the interchange of the measured links leaves the shared qutrit in place and
interchanges the two measured qubits, so at every record it moves Y acts at the qubits (2). -/
theorem weight_factors :
    wX 3 2 = 3 ∧ linkExchange objectTwoPoint 0 = 0 ∧ linkExchange objectTwoPoint 1 = 2 ∧
    linkExchange objectTwoPoint 2 = 1 ∧
    (recs 3 2).all (fun r => !moved objectTwoPoint r.form || wY objectWorld objectTwoPoint r == 2) = true := by
  decide +kernel

/-- The object is a two-point configuration, and its qutrit is shared. -/
theorem object_is_two_point : TwoPoint.valid objectWorld objectTwoPoint = true ∧
    objectWorld.shared 0 = true := by decide +kernel

/-- The object's links are of unequal type, a qutrit with a qubit: none has two ends of one dimension
(`isPair`). -/
theorem object_links_unequal : objectWorld.links.all (fun l => !objectWorld.isPair l) = true := by
  decide +kernel

/-- The readout-dimension rule, evaluated at the object: 24 at the unmeasured link times 36 at each measured link. -/
theorem readout_dimension : readoutDim objectWorld objectTwoPoint = 24 * 36 * 36 := by decide +kernel

/-- THE VALUE. The readout of the two-point configuration of the qutrit--qubit link is
(79 + 48 sqrt 2 + 42 sqrt 3 + 3 sqrt 6) / 31104. -/
theorem dressing_of_the_qutrit_qubit_link :
    readout objectWorld objectTwoPoint = ([(1, 79), (2, 48), (3, 42), (6, 3)], 31104) := by
  decide +kernel

/-! ## A5. Selection: the link and its configuration -/

/-- A reader's measurements fix an end exactly when the end is no larger than the reader, checked against
the definition `fixesFar` at every pair of dimensions from 2 to 6. -/
theorem fixesFar_iff_le : (List.range 7).all (fun r => (List.range 7).all (fun e =>
    if 2 ≤ r ∧ 2 ≤ e then fixesFar r e == decide (e ≤ r) else true)) = true := by decide +kernel

/-- Measurable types are exactly those with both ends of dimension at most three. -/
theorem measurable_iff (d1 d2 : Nat) : measurable d1 d2 ↔ d1 ≤ 3 ∧ d2 ≤ 3 := by
  simp only [measurable, readers, spansEnd, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left,
    or_false]
  omega

/-- SELECTION UNDER THE MEASUREMENT BOUND (the bound as a hypothesis). -/
theorem selection_under_measurement_bound (Measurable : Nat → Nat → Prop) (hcap : MeasurementBound Measurable)
    (d1 d2 : Nat) (h1 : 2 ≤ d1) (h2 : 2 ≤ d2) (hr : Measurable d1 d2) (hq : actingCharge d1 d2) :
    (d1 = 2 ∧ d2 = 3) ∨ (d1 = 3 ∧ d2 = 2) := by
  have h6 : d1 * d2 ≤ 6 := (hcap d1 d2 h1 h2).mp hr
  have a1 : d1 ≤ 3 := by
    rcases Nat.lt_or_ge 3 d1 with h | h
    · have : 4 * 2 ≤ d1 * d2 := Nat.mul_le_mul h h2
      omega
    · exact h
  have a2 : d2 ≤ 3 := by
    rcases Nat.lt_or_ge 3 d2 with h | h
    · have : 2 * 4 ≤ d1 * d2 := Nat.mul_le_mul h1 h
      omega
    · exact h
  unfold actingCharge at hq
  omega

/-- A type measured through an end has both ends of dimension at most three. -/
theorem measurableThrough_bound (a b : Nat) (h : measurableThrough a b) : a ≤ 3 ∧ b ≤ 3 := by
  obtain ⟨⟨r, hr, hra⟩, hba, _⟩ := h
  simp [readers] at hr
  unfold spansEnd at hra
  omega

/-- THE READERS REPRODUCE THE BOUND. A type is measurable by the readers exactly when d1 d2 ≤ 6: (2,2), (2,3)
measured at the qutrit, and (3,2); (3,3) is dark because its far end is a qutrit whichever end is measured,
and every type with an end of dimension 4 or more is dark. -/
theorem readers_reproduce_the_bound (d1 d2 : Nat) (h1 : 2 ≤ d1) (h2 : 2 ≤ d2) :
    measurableByReaders d1 d2 ↔ d1 * d2 ≤ 6 := by
  by_cases hs : d1 ≤ 3 ∧ d2 ≤ 3
  · rcases (by omega : d1 = 2 ∨ d1 = 3) with rfl | rfl <;>
      rcases (by omega : d2 = 2 ∨ d2 = 3) with rfl | rfl <;>
      (unfold measurableByReaders measurableThrough absorbsConjugation spansEnd; decide)
  · constructor
    · intro h
      rcases h with h | h
      · have := measurableThrough_bound _ _ h; omega
      · have := measurableThrough_bound _ _ h; omega
    · intro h
      exfalso; apply hs
      constructor
      · by_cases hc : d1 ≤ 3
        · exact hc
        · have : 4 * 2 ≤ d1 * d2 := Nat.mul_le_mul (by omega) h2
          omega
      · by_cases hc : d2 ≤ 3
        · exact hc
        · have : 2 * 4 ≤ d1 * d2 := Nat.mul_le_mul h1 (by omega)
          omega

/-- Measurability by the readers satisfies the measurement bound, so the selection under the bound holds for it with no
hypothesis. -/
theorem readers_satisfy_the_bound : MeasurementBound measurableByReaders :=
  fun d1 d2 h1 h2 => readers_reproduce_the_bound d1 d2 h1 h2

/-- THE CONFIGURATION, the Supplement's Uniqueness theorem. A two-point configuration that obeys the end rule, with a measurable type and an
acting charge, has a qutrit center and three qubit arms, two of them measured: it is the object. -/
theorem configuration_unique (c : Config) (h2 : 2 ≤ c.center) (htp : c.twoPoint) (hend : c.endRule)
    (hr : ∀ a ∈ c.arms, 2 ≤ a.far ∧ measurable c.center a.far)
    (hq : ∀ a ∈ c.arms, actingCharge c.center a.far) :
    c.center = 3 ∧ (∀ a ∈ c.arms, a.far = 2) ∧ (c.arms.filter (·.measured)).length = 2 := by
  obtain ⟨_, hreads, hsame⟩ := htp
  -- a measured arm exists
  have hne : c.arms.filter (·.measured) ≠ [] := by
    intro h; rw [h] at hreads; simp at hreads
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
  rw [List.mem_filter] at ha
  obtain ⟨haM, haR⟩ := ha
  have hfix := hend a haM haR
  obtain ⟨hfar2, hra⟩ := hr a haM
  rw [measurable_iff] at hra
  have hqa := hq a haM
  unfold actingCharge at hqa
  have hcen : c.center = 3 ∧ a.far = 2 := by
    have hc : c.center = 2 ∨ c.center = 3 := by omega
    have hf : a.far = 2 ∨ a.far = 3 := by omega
    rcases hc with hc | hc <;> rcases hf with hf | hf
    · omega
    · rw [hc, hf] at hfix
      have : fixesFar 2 3 = false := by decide +kernel
      rw [this] at hfix
      exact absurd hfix (by decide)
    · exact ⟨hc, hf⟩
    · omega
  refine ⟨hcen.1, ?_, hreads⟩
  intro b hb
  rw [hsame b hb a haM]
  exact hcen.2

/-- The object is an instance: a qutrit center with arms to three qubits, the first two measured. -/
def objectConfig : Config := ⟨3, [⟨2, true⟩, ⟨2, true⟩, ⟨2, false⟩]⟩
/-- It is the configuration of the object world. -/
theorem object_config_of_world : configOf objectWorld objectTwoPoint = objectConfig := by decide +kernel
theorem object_config_two_point : objectConfig.twoPoint := by
  refine ⟨rfl, rfl, ?_⟩
  intro a ha b hb
  simp [objectConfig] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rfl
theorem object_config_end_rule : objectConfig.endRule := by
  intro a ha _
  simp [objectConfig] at ha
  rcases ha with rfl | rfl | rfl <;> decide +kernel

/-! ## A6. Further facts -/

/-- Permutations of a list. -/
def insertAll {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)
def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertAll x)
/-- Phase exponent vectors (fourth roots of unity) of length n. -/
def phaseVectors : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (phaseVectors n).flatMap (fun v => [0, 1, 2, 3].map (· :: v))
/-- A finite group G_d of gauge transformations: monomial matrices with fourth-root phases, as (permutation, phases); column k carries phase
i^(e_k) at row p_k. -/
def matchingGroup (d : Nat) : List (List Nat × List Nat) :=
  (perms (List.range d)).flatMap (fun p => (phaseVectors d).map (fun e => (p, e)))
/-- The trace of a monomial matrix: the sum of its phases at its fixed points. -/
def traceMono (g : List Nat × List Nat) : GI :=
  ((List.range g.1.length).filter (fun k => g.1.getD k 0 == k)).foldl
    (fun s k => GI.add s (GI.ipow (g.2.getD k 0))) GI.zero

/-- These groups have orders 32 and 384 (Lemma "The gauge transformations of an end"). -/
theorem matching_group_orders : (matchingGroup 2).length = 32 ∧ (matchingGroup 3).length = 384 := by
  decide +kernel

/-- Such a monomial matrix with Gaussian-integer entries: column k carries i^(e_k) at row p_k. -/
def monoMat (g : List Nat × List Nat) : Mat GI :=
  Mat.tabulate g.1.length g.1.length (fun r c => if g.1.getD c 0 = r then GI.ipow (g.2.getD c 0) else GI.zero)
def conjMat (a : Mat GI) : Mat GI := a.map (·.map GI.conj)
def det2 (a : Mat GI) : GI :=
  GI.sub (GI.mul (Mat.get GI.zero a 0 0) (Mat.get GI.zero a 1 1)) (GI.mul (Mat.get GI.zero a 0 1) (Mat.get GI.zero a 1 0))
def traceG (a : Mat GI) : GI := ((List.range a.length).map (fun i => Mat.get GI.zero a i i)).foldl GI.add GI.zero
/-- sigma_y. -/
def sigmaY : Mat GI := [[GI.zero, ⟨0, -1⟩], [GI.I, GI.zero]]

/-- AT A QUBIT A GAUGE TRANSFORMATION UNDOES THE CONJUGATION: sigma_y conj(U) sigma_y = det(conj U) U for every element U of the finite
group G_2, so on observables conj(U) acts as U does after sigma_y. -/
theorem qubit_absorbs_conjugation :
    (matchingGroup 2).all (fun g =>
      Mat.mulG (Mat.mulG sigmaY (conjMat (monoMat g))) sigmaY ==
        Mat.scaleG (det2 (conjMat (monoMat g))) (monoMat g)) = true := by decide +kernel

/-- AT A QUTRIT NONE DOES: the obstruction. For U = diag(i, 1, 1) in G_3, a unitary V with
V conj(U) V^-1 = c U would give tr conj(U) = c tr U and tr conj(U)^2 = c^2 tr U^2. Here
tr U^2 = tr conj(U)^2 = 1, so c^2 = 1, yet (tr conj U)^2 = 3 - 4i differs from (tr U)^2 = 3 + 4i.
(The similarity step is standard and not formalized here.) -/
theorem qutrit_conjugation_obstruction :
    let U := monoMat ([0, 1, 2], [1, 0, 0])
    U ∈ (matchingGroup 3).map monoMat ∧
    traceG (Mat.mulG U U) = GI.one ∧ traceG (Mat.mulG (conjMat U) (conjMat U)) = GI.one ∧
    GI.mul (traceG (conjMat U)) (traceG (conjMat U)) ≠ GI.mul (traceG U) (traceG U) := by
  decide +kernel

/-- THE COMMUTANT (Lemma "The commutant"). The commutant of U ⊗ conj(U) over G_d has dimension three at d = 2, 3:
by the character formula, the sum of |tr U|^4 over the group is three times its order. -/
theorem commutant_dimension :
    ((matchingGroup 2).map (fun g => GI.normSq (traceMono g) * GI.normSq (traceMono g))).foldl (· + ·) 0
      = 3 * ((matchingGroup 2).length : Int) ∧
    ((matchingGroup 3).map (fun g => GI.normSq (traceMono g) * GI.normSq (traceMono g))).foldl (· + ·) 0
      = 3 * ((matchingGroup 3).length : Int) := by decide +kernel

/-- THE JOIN (Lemma "The join is unitary"). Joining the two measured links at the qutrit by the qutrit pair succeeds, in
ordinary quantum mechanics, with probability 1/6: with psi the product of the two pair kets and v its
overlap with the qutrit pair, |v|^2 / (3 |psi|^2) = 1/6. -/
def psi (a b c d : Nat) : Int := pairKet 3 2 a b * pairKet 3 2 c d
def sumSq (xs : List Int) : Int := (xs.map (fun x => x * x)).foldl (· + ·) 0
def psiNormSq : Int := sumSq ((List.range 3).flatMap (fun a => (List.range 2).flatMap (fun b =>
  (List.range 3).flatMap (fun c => (List.range 2).map (fun d => psi a b c d)))))
def overlapNormSq : Int := sumSq ((List.range 2).flatMap (fun b => (List.range 2).map (fun d =>
  ((List.range 3).map (fun i => psi i b i d)).foldl (· + ·) 0)))
theorem join_probability : 6 * overlapNormSq = 3 * psiNormSq := by decide +kernel

/-! ## A7. The main theorem and the axiom report -/

/-- MAIN THEOREM. With the definitions of A1 and no hypothesis: the object is a two-point configuration of the qutrit--qubit link;
measurements at the qutrit fix the qubit and measurements at the qubit do not fix the qutrit (the end rule); every record of the link,
oriented by the end rule, is an eigenvector of the interchange of the measurements; and the normalized readout is (79 + 48 sqrt 2 + 42 sqrt
3 + 3 sqrt 6) / 31104. -/
theorem main :
    TwoPoint.valid objectWorld objectTwoPoint = true ∧
    fixesFar (objectWorld.dim objectTwoPoint.center) (objectWorld.dim objectTwoPoint.measured1.2) = true ∧
    fixesFar (objectWorld.dim objectTwoPoint.measured1.2) (objectWorld.dim objectTwoPoint.center) = false ∧
    (records (measuredEnd (objectWorld.dim objectTwoPoint.center) (objectWorld.dim objectTwoPoint.measured1.2))
        (farEnd (objectWorld.dim objectTwoPoint.center) (objectWorld.dim objectTwoPoint.measured1.2))).all
      (fun f => neZ (parity f)) = true ∧
    readout objectWorld objectTwoPoint = ([(1, 79), (2, 48), (3, 42), (6, 3)], 31104) := by
  refine ⟨object_is_two_point.1, ?_, ?_, ?_, dressing_of_the_qutrit_qubit_link⟩ <;> decide +kernel


/-! ## A8. Counts from the same records: the nucleon's S_1, and the measured ends with the state held (v's relation)

What this section checks, on Part A's definitions alone: the sum of k over the object's records, with `recs` and
`kOf` exactly as `readout` takes them; that sum times the outcomes of a swap on a (3,3) string; the readout-dimension rule with the state
held, an arm whole where its ends are fixed by a measurement or by a stored outcome; and the gauge interpretation's units, the charged
unit's rival interpretations, the space of the measured ends less the generators of the basis changes no record fixes, by the gauge
interpretation's count at the held arm: under the site rule, 36^3 - 3, and with the changes taken copy by copy, 36^3 - 11. The charged unit
itself, 36^3 - 4^2 (Secs. S17 and S22), is A9's.
What rests on the paper: that a swap on a (d,d) string has d^2 outcomes, the displacements (Lemma "The swap's outcomes");
that the nucleon's S_1 counts the ways of the coupling's records where a body's measurements meet at a color singlet,
with the one unmeasured (3,3) string as its state; that S_1 counts a record's k, the square of the amplitude
sqrt k the coupling takes, as the ways the record is held; that a charged body's mass takes the same object, the
qutrit with its three qubit arms, with the condensate as its state, held at one end, and that the stored outcome makes
that arm whole; that the measurements' records fix the basis changes at every copy the measurements reach, and by the site rule at
every copy of the same qudit (entered below as a definition); the network at the dark doublet; that the hub's basis is free (argued in the
Supplement, not computed: the count below is 3 with it free and 0 with it fixed); and the counts taken as masses, the relation v = (S/67)^2
m_e with Part B's S_1 of network E (the paper's S is the charged unit, 36^3 - 4^2; Part F evaluates the relation at the two rival
interpretations against v taken from G_F), and the corrections of the paper's equation for m_p/m_e, (1 - alpha^3)[1 - alpha^3 - alpha^2 (1 -
alpha)/3] (Sec. S17, Mass). -/

/-- The ways of a configuration's records: the sum over its records of k, the squared weight, with the records
oriented by the end rule as in `readout`. -/
def recordWays (w : World) (t : TwoPoint) : Nat :=
  let dc := w.dim t.center
  let df := w.dim t.measured1.2
  (recs (measuredEnd dc df) (farEnd dc df)).foldl (fun acc r => acc + kOf (wX dc df) w t r) 0

/-- The outcomes of a swap on a (d,d) string: d^2, the displacements (the Supplement's Lemma "The swap's outcomes"). -/
def stringOutcomes (d : Nat) : Nat := d * d

/-- The readout-dimension rule with the state held: an arm is whole where its ends are fixed, by a measurement or by a stored outcome, and
traceless where it is carried unmeasured; with the state held, no arm is unmeasured. -/
def heldReadoutDim (w : World) (t : TwoPoint) : Nat :=
  registerDim w (fun l => l == t.measured1 || l == t.measured2 || l == t.state)

theorem record_ways : recordWays objectWorld objectTwoPoint = 319 := by decide +kernel

theorem nucleon_first_power : stringOutcomes 3 * recordWays objectWorld objectTwoPoint = 2871 := by
  decide +kernel

theorem held_readout_dimension : heldReadoutDim objectWorld objectTwoPoint = 36 * 36 * 36 := by decide +kernel

/-! ### The unit: the gauge interpretation's count (the Supplement's "The fixing rule")

The unit counts the operators on the measured ends less the generators of the basis changes at an arm's ends that no
record fixes, changes that no measurement or stored outcome can detect, which the second clause makes gauge: their generators are
constraints, no operators of the unit, Dirac's count at the bare operator. A change of basis is special unitary, so its generators are the
observables of `tracelessBasis`, Hermitian as the symmetric and diagonal ones and i times the antisymmetric ones. A generator acts on all
copies whose basis changes as one: under the site rule, every copy of a qudit (per site); in the alternative, each copy by itself (per
copy). The generators no record fixes are those whose action keeps every record: here the null space of the conditions [X, r] = 0, computed
as the null space of their Gram matrix (the sum over records of the trace pairings of two generators' commutators with the record, zero
between a real and an imaginary generator, since the records are real), whose rank is theirs. The count is the dimension of their action on
the object's arms: the null space's dimension less that of its part with every arm unit's generator zero. A generator lies in this space
only where every arm is whole (it is the identity at the other arms), so the unit subtracts the count only there. -/

/-- Integer matrices: sum, zero, identity, Kronecker product, transpose, product, difference. -/
def addZ (a b : Mat Int) : Mat Int := List.zipWith (List.zipWith (· + ·)) a b
def zeroRowZ (n : Nat) : List Int := List.replicate n 0
def zeroZ (n : Nat) : Mat Int := List.replicate n (zeroRowZ n)
def idZ (d : Nat) : Mat Int := (List.range d).map (fun i => (List.range d).map (fun j => if i = j then 1 else 0))
def kronZ (a b : Mat Int) : Mat Int :=
  a.flatMap (fun ra => b.map (fun rb => ra.flatMap (fun x => rb.map (fun y => x * y))))
def kronAll (ms : List (Mat Int)) : Mat Int := match ms with
  | [] => [[1]]
  | m :: rest => rest.foldl kronZ m
def dotZ (x y : List Int) : Int := (List.zipWith (· * ·) x y).foldl (· + ·) 0
def transZ : Mat Int → Mat Int
  | [] => []
  | [r] => r.map (fun x => [x])
  | r :: rs => List.zipWith List.cons r (transZ rs)
def mulT (a b : Mat Int) : Mat Int := let bt := transZ b; a.map (fun row => bt.map (fun col => dotZ row col))

/-- Rank by fraction-free elimination with Bareiss's exact division by the previous pivot, which keeps the entries
the minors of the matrix (the elimination of `rank` without it squares their size at every pivot). -/
def rankBAux : Nat → Int → List (List Int) → Nat
  | 0, _, _ => 0
  | fuel + 1, prev, rows =>
    match rows.filter (fun r => r.any neZ) with
    | [] => 0
    | r :: rest =>
      let c := (r.findIdx? neZ).getD 0
      let a := r.getD c 0
      let rest' := rest.map (fun s => let b := s.getD c 0; List.zipWith (fun x y => (a * x - b * y) / prev) s r)
      1 + rankBAux fuel a rest'
def rankB (rows : List (List Int)) : Nat := rankBAux rows.length 1 rows

/-- The copies of a network, each a qudit's copy on one of its links (SHARED), as (qudit, dimension). -/
abbrev Copies := List (Nat × Nat)

/-- The copies of a list of links, two per link, its first end and then its second. -/
def linkCopies (w : World) (ls : List (Nat × Nat)) : Copies :=
  ls.flatMap (fun l => [(l.1, w.dim l.1), (l.2, w.dim l.2)])
/-- The object's arms as copies, in the order of the two-point configuration's links: measurement 1's centre copy
and far end, measurement 2's, and the state arm's. The measurements' copies are the four slots, slot 2r + e. -/
def armCopies (w : World) (t : TwoPoint) : Copies := linkCopies w [t.measured1, t.measured2, t.state]
/-- The copies the measurements reach: their four slots. -/
def measuredCopies (w : World) (t : TwoPoint) : List Nat := List.range (linkCopies w [t.measured1, t.measured2]).length

/-- The hub at the dark doublet: a ququart, carried as one copy per link on its four links. -/
def hubDim : Nat := 4
/-- The held object's network (the Supplement's "Composite ends and the condensate"): the arm copies; at the dark doublet,
the state arm's far end, its copy on the stored outcome's own (2,4) link; the hub's copies, the first on that link; the doublet's
copy on the held tick, a (2,2) link; and the tick's far qubit, a further qudit, with its copy on the tick and one onward. -/
def heldNet (w : World) (t : TwoPoint) : Copies :=
  let doublet := (t.state.2, w.dim t.state.2)
  armCopies w t ++ [doublet] ++ List.replicate hubDim (w.qudits, hubDim) ++ [doublet] ++
    List.replicate 2 (w.qudits + 1, w.dim t.state.2)
/-- The hub's copies in the held network. -/
def hubCopies (w : World) (t : TwoPoint) : List Nat := List.range' ((armCopies w t).length + 1) hubDim

/-- A record on a network: the copies it acts on and its matrix there, the tensor product in that order. -/
abbrev Record := List Nat × Mat Int
/-- The stored outcome's record: an insertion fixes what it holds, its own (2,4) link at the dark doublet; the record is the
projector on that link's pair ket (DISTILLING), unnormalized, at the hub's first copy and the doublet's copy on it. -/
def storedRecord (w : World) (t : TwoPoint) : Record :=
  let n := (armCopies w t).length
  let dD := w.dim t.state.2
  let ket := (List.range hubDim).flatMap (fun i => (List.range dD).map (fun j => pairKet hubDim dD i j))
  ([n + 1, n], ket.map (fun x => ket.map (fun y => x * y)))

/-- The unit to which each copy belongs, whose basis changes as one, with its dimension: under the site rule the qudit, on all its copies
alike (per site); per copy, the copy. -/
def unitsOf (perSite : Bool) (net : Copies) : List (Nat × Nat) :=
  (net.zip (List.range net.length)).map (fun cp => (if perSite then cp.1.1 else cp.2, cp.1.2))
/-- A generator: its unit, its dimension, and its observable. -/
abbrev Gen := Nat × Nat × Nat
/-- The generators of the units that contain no fixed copy: each unit once, in the order of its first copy, with the observables of its
dimension. The fixed copies are the measurements' slots, whose bases the measurements' records fix (and, in the control, the hub's
copies). -/
def freeGens (perSite : Bool) (net : Copies) (fixedCopies : List Nat) : List Gen :=
  let uc := unitsOf perSite net
  let fixedUnits := fixedCopies.map (fun c => (uc.getD c (0, 0)).1)
  let units := uc.foldl (fun acc u =>
    if acc.any (fun v => v.1 == u.1) || fixedUnits.contains u.1 then acc else acc ++ [u]) []
  units.flatMap (fun u => (List.range (tracelessBasis u.2).length).map (fun k => (u.1, u.2, k)))
/-- An antisymmetric observable, whose Hermitian generator is i times it: of the d(d-1) off-diagonal ones, the second half. -/
def isAnti (g : Gen) : Bool :=
  decide (g.2.1 * (g.2.1 - 1) / 2 ≤ g.2.2) && decide (g.2.2 < g.2.1 * (g.2.1 - 1))
/-- A generator on a record's copies (given by their units): its observable at each copy in its unit, the identity at the others. -/
def genOn (g : Gen) (su : List (Nat × Nat)) : Mat Int :=
  let letter := (tracelessBasis g.2.1).getD g.2.2 []
  let terms := (List.range su.length).filterMap (fun p =>
    if (su.getD p (0, 0)).1 == g.1 then
      some (kronAll ((su.zip (List.range su.length)).map (fun uq => if uq.2 = p then letter else idZ uq.1.2)))
    else none)
  match terms with
  | [] => []
  | m :: ms => ms.foldl addZ m
/-- The entries of the commutator of a generator with a record. -/
def commEntries (g : Gen) (su : List (Nat × Nat)) (m : Mat Int) : List Int :=
  let x := genOn g su
  (List.zipWith (List.zipWith (· - ·)) (mulT x m) (mulT m x)).flatten

/-- A matrix over the generators a mask selects, placed among all the generators. -/
def expandRow (mask : List Bool) (row : List Int) : List Int := match mask with
  | [] => []
  | true :: ms => match row with
    | x :: xs => x :: expandRow ms xs
    | [] => 0 :: expandRow ms []
  | false :: ms => 0 :: expandRow ms row
def embedAux (full : List Bool) : List Bool → Mat Int → Mat Int
  | [], _ => []
  | true :: ms, r :: rs => expandRow full r :: embedAux full ms rs
  | true :: ms, [] => zeroRowZ full.length :: embedAux full ms []
  | false :: ms, L => zeroRowZ full.length :: embedAux full ms L
def embedZ (mask : List Bool) (L : Mat Int) : Mat Int := embedAux mask mask L
/-- The rows and columns a mask keeps. -/
def selectZ (keep : List Bool) (G : Mat Int) : Mat Int :=
  ((G.zip keep).filter (·.2)).map (fun rk => ((rk.1.zip keep).filter (·.2)).map (·.1))

/-- The Gram matrix of the conditions [X, r] = 0 over the generators: for each record, the trace pairings of the
commutators of the generators acting on its copies, zero between a real and an imaginary generator. -/
def gram (perSite : Bool) (net : Copies) (gs : List Gen) (recs : List Record) : Mat Int :=
  let uc := unitsOf perSite net
  recs.foldl (fun G r =>
    let su := r.1.map (fun c => uc.getD c (0, 0))
    let mask := gs.map (fun g => su.any (fun u => u.1 == g.1))
    let vs := (gs.filter (fun g => su.any (fun u => u.1 == g.1))).map (fun g => (isAnti g, commEntries g su r.2))
    addZ G (embedZ mask (vs.map (fun a => vs.map (fun b => if a.1 == b.1 then dotZ a.2 b.2 else 0)))))
    (zeroZ gs.length)

/-- The gauge generators and their count on the arms: the null space's dimension, and that dimension less the
null space's with every arm unit's generator zero. -/
def gaugeAndCount (perSite : Bool) (net : Copies) (fixedCopies arms : List Nat) (recs : List Record) : Nat × Nat :=
  let gs := freeGens perSite net fixedCopies
  let uc := unitsOf perSite net
  let armUnits := arms.map (fun c => (uc.getD c (0, 0)).1)
  let G := gram perSite net gs recs
  let keep := gs.map (fun g => !(armUnits.contains g.1))
  let gauge := gs.length - rankB G
  (gauge, gauge - ((keep.filter id).length - rankB (selectZ keep G)))

/-- The held object's count, per site or per copy, with the hub's basis free or fixed: the generators no record fixes, the measurements'
records fixing their slots' bases and the stored outcome's record kept, and their count on the arms. -/
def heldCount (perSite hubFixed : Bool) (w : World) (t : TwoPoint) : Nat × Nat :=
  gaugeAndCount perSite (heldNet w t) (measuredCopies w t ++ (if hubFixed then hubCopies w t else []))
    (List.range (armCopies w t).length) [storedRecord w t]
/-- The coupling's object, its third arm carried unmeasured, with no stored outcome: per site the generators no record fixes. -/
def alphaCount (w : World) (t : TwoPoint) : Nat × Nat :=
  gaugeAndCount true (armCopies w t) (measuredCopies w t) (List.range (armCopies w t).length) []

/-- The unit: the dimension of the space of the measured ends less the count, which lies in this space only where every arm is whole. -/
def unitDim (w : World) (fixed : Nat × Nat → Bool) (count : Nat) : Nat :=
  registerDim w fixed - (if w.links.all fixed then count else 0)
/-- The readout's unit, its measured arms recorded and its third arm unmeasured: no generator lies in its space. -/
def readoutUnit (w : World) (t : TwoPoint) : Nat :=
  unitDim w (fun l => l == t.measured1 || l == t.measured2) (alphaCount w t).2
/-- The gauge interpretation's unit with the state held, under the site rule, the hub's basis free: a rival interpretation of the charged
unit (the paper's is 36^3 - 4^2, A9's `chargedUnit`). -/
def heldUnit (w : World) (t : TwoPoint) : Nat :=
  unitDim w (fun l => l == t.measured1 || l == t.measured2 || l == t.state) (heldCount true false w t).2
/-- The other rival interpretation: the gauge interpretation's unit with the state held and the changes taken copy by copy. -/
def heldUnitPerCopy (w : World) (t : TwoPoint) : Nat :=
  unitDim w (fun l => l == t.measured1 || l == t.measured2 || l == t.state) (heldCount false false w t).2

/-- The measurements' slots are the arm copies' first four, of the slots' dimensions. -/
theorem measured_slots :
    (measuredCopies objectWorld objectTwoPoint).all (fun s =>
      ((armCopies objectWorld objectTwoPoint).getD s (0, 0)).2 == slotDim 3 2 s) = true := by decide +kernel

/-- THE SITE RULE'S COUNT, 3. Per site, with the hub's basis free: 21 generators no measurement fixes (the doublet's 3, the hub's 15, the
tick qubit's 3), 10 of them keeping the stored outcome's record, and 3 acting on the arms, the doublet's SU(2), each offset at the hub. -/
theorem held_count : heldCount true false objectWorld objectTwoPoint = (10, 3) := by decide +kernel

/-- With the hub's basis fixed as well, none acts on the arms: the 3 rests on the hub's basis being free. -/
theorem held_count_hub_fixed : heldCount true true objectWorld objectTwoPoint = (3, 0) := by decide +kernel

/-- THE ALTERNATIVE, 11. Per copy: 72 generators keep the stored outcome's record, and 11 act on the arms, the held arm's qutrit
copy's SU(3) and its qubit copy's SU(2). -/
theorem held_count_per_copy : heldCount false false objectWorld objectTwoPoint = (72, 11) := by decide +kernel

/-- The coupling's object: per site 3 generators no record fixes, all on its third arm, which is traceless. -/
theorem alpha_count : alphaCount objectWorld objectTwoPoint = (3, 3) := by decide +kernel

theorem readout_unit : readoutUnit objectWorld objectTwoPoint = 24 * 36 * 36 := by
  unfold readoutUnit; rw [alpha_count]; decide +kernel

theorem held_unit_site_rule : heldUnit objectWorld objectTwoPoint = 36 * 36 * 36 - 3 := by
  unfold heldUnit; rw [held_count]; decide +kernel

theorem held_unit_per_copy : heldUnitPerCopy objectWorld objectTwoPoint = 36 * 36 * 36 - 11 := by
  unfold heldUnitPerCopy; rw [held_count_per_copy]; decide +kernel

/-! ## A9. The charged unit: the space of the measured ends with the state held, less the whole algebra of the two qubits that the stored
outcome and the measurement at the weak dock fix together

What this section checks, on A8's definitions: a copy's identity and traceless observables (`tracelessBasis`) are a basis of its operators,
and only the identity has a nonzero trace, at a qubit and at a qutrit (`op_basis`); so a product of these over all copies has a nonzero
trace over every copy but two only where it is the identity at each of the others, and those products are the operators on the two. For the
held arm's qubit end, the dark doublet's qubit (the state arm's far copy), with a measurement's far qubit, the weak dock's, the conditions
that keep the two qubits' reduced state, one for each operator on them, have a Gram matrix of rank 16 = 4^2, the whole algebra of the two
qubits, the trace among them (`fixed_together`); the two measurements are alike, and the rank is the same at either, so which measurement is
the weak dock's is no choice the count depends on. The unit, that space less that algebra, is 36^3 - 4^2 (`charged_unit`), the paper's S.
What rests on the paper ("The fixing rule"): that the stored outcome of a charged mass and the measurement at its weak dock fix together the
reduced state of the dark doublet's qubit and the weak dock's; that the weak dock's qubit is a measurement's far end (the docks are the
measurements' free slots, "Where the measurement of a charged body stops"); that no operator of a unit moves what a measurement or a stored
outcome fixes (the second clause's second half), so the unit counts the operators whose trace over every other copy vanishes; and the
standard facts that the products of the copies' bases are a basis of the whole space and that the trace over the other copies maps this
space onto the two qubits' algebra, so that the operators it keeps number the dimension less the rank checked here. The rival
interpretations of A8 (36^3 - 3, 36^3
- 11) are counts of generators no record fixes; this is the count of what the stored outcome and the measurement fix. -/

/-- The identity and the traceless observables at an end of dimension d: a basis of its operators. -/
def opBasis (d : Nat) : List (Mat Int) := idZ d :: tracelessBasis d

/-- The operators on two copies of a network: the products of their bases, the first copy's factor first. -/
def pairOps (net : Copies) (a b : Nat) : List (Mat Int) :=
  (opBasis (net.getD a (0, 0)).2).flatMap (fun x => (opBasis (net.getD b (0, 0)).2).map (fun y => kronZ x y))

/-- The conditions that keep two copies' reduced state, one for each operator on them, the trace pairing of the
operator with the change's trace over the other copies: their Gram matrix, the operators' trace pairings tr(x^T y),
the sum of their entries' products. -/
def pairGram (net : Copies) (a b : Nat) : Mat Int :=
  let ops := pairOps net a b
  ops.map (fun x => ops.map (fun y => dotZ x.flatten y.flatten))

/-- The held arm's qubit end, the dark doublet's qubit: the state arm's far copy, the last of the arms' copies. -/
def doubletCopy (w : World) (t : TwoPoint) : Nat := (armCopies w t).length - 1
/-- Measurement r's far copy, slot 2r + 1: a dock's qubit, the weak dock's at one measurement and the singlet dock's at the other.
-/
def dockCopy (r : Nat) : Nat := 2 * r + 1

/-- What the stored outcome and the measurement at the weak dock fix together, counted: the rank of the conditions on the reduced
state of the dark doublet's qubit and the dock's qubit at measurement r. -/
def fixedTogether (w : World) (t : TwoPoint) (r : Nat) : Nat :=
  rankB (pairGram (armCopies w t) (dockCopy r) (doubletCopy w t))

/-- The charged unit: the space of the measured ends with the state held, less what the stored outcome and the measurement at the weak dock
fix together, the weak dock met by the first measurement (`fixed_together` gives the same count at the second). -/
def chargedUnit (w : World) (t : TwoPoint) : Nat :=
  unitDim w (fun l => l == t.measured1 || l == t.measured2 || l == t.state) (fixedTogether w t 0)

/-- At a qubit and at a qutrit, the identity and the traceless observables are a basis of the operators, and only the identity has a nonzero
trace. -/
theorem op_basis :
    [2, 3].all (fun d => rankB ((opBasis d).map (·.flatten)) == d * d &&
      (opBasis d).map Mat.traceZ == ((d : Int) :: List.replicate (d * d - 1) 0)) = true := by decide +kernel

/-- THE CHARGED UNIT'S COUNT, 4^2 = 16. The conditions on the two qubits' reduced state have rank 16, the whole algebra
of the two qubits, with the weak dock at either measurement. -/
theorem fixed_together :
    fixedTogether objectWorld objectTwoPoint 0 = 16 ∧ fixedTogether objectWorld objectTwoPoint 1 = 16 := by
  decide +kernel

/-- THE CHARGED UNIT, S = 36^3 - 4^2: the space of the measured ends with the state held, less the whole algebra of the two qubits. -/
theorem charged_unit : chargedUnit objectWorld objectTwoPoint = 36 * 36 * 36 - 16 := by decide +kernel

end Coupling

end ChainTheory
