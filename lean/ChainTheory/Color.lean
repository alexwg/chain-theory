import ChainTheory.Algebra

/- ChainTheory.Color: Part H, color: valence, the adjoint's split, and triality.
   Checks Sec. S10 (Symmetries) and the valence at color ends of Sec. S4 (Measurement). -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part H. Color: valence, the adjoint's split, and triality -/

/-!
What this part checks: on n copies of a qutrit, each a triplet or an antitriplet, the number of SU(3)-invariant
states, counted as the weight-zero states that both raising operators E_01 and E_12 annihilate; that three triplets
hold one invariant and four and five none; that six hold five, counted by the lattice words, the standard tableaux of
the three-row rectangle, which give one, none, and none for three to five as the rank does (the site rule's valence,
Table "What the Knowability Theorem gives"; the rank's count for six exceeds the kernel's memory here); that a triplet
and an antitriplet hold one, so their nine states split as 1 + 8; and that on up to six copies a weight-zero state,
so a color singlet, exists only when the triplets outnumber the antitriplets by a multiple of three (triality, so
baryon number changes only in threes).
The basis states are the words over {0, 1, 2}; a triplet slot counts its letter +1 and an antitriplet slot -1, and the
weight is (c_0 - c_1, c_1 - c_2); E_ij moves a triplet slot's letter j to i, and an antitriplet slot's letter i to j with sign -1
(the dual action, -E_ji). The count is the number of weight-zero words less the rank of their images, by Bareiss's elimination.
What rests on standard facts: that an invariant has weight zero and is annihilated by the raising operators, and that a
weight-zero state annihilated by them spans a trivial representation (highest-weight theory); that the lattice words
count the invariants (Schur-Weyl duality with the Pieri rule); what rests on the paper: that a change of basis at a full site acts alike on
its copies (the site rule), so that its states are counted as SU(3) invariants.
This part's main theorem depends on Part 0 alone.
-/

namespace Color

/-- All words of length n over {0, 1, 2}. -/
def words : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun w => [0 :: w, 1 :: w, 2 :: w]

/-- The signed number of slots carrying each letter, on slots of the given orientations (+1 a triplet, -1 an antitriplet). -/
def counts (types : List Int) (w : List Nat) : Int × Int × Int :=
  (List.zip types w).foldl (fun acc p =>
    if p.2 = 0 then (acc.1 + p.1, acc.2.1, acc.2.2)
    else if p.2 = 1 then (acc.1, acc.2.1 + p.1, acc.2.2)
    else (acc.1, acc.2.1, acc.2.2 + p.1)) (0, 0, 0)

/-- The SU(3) weight, (c_0 - c_1, c_1 - c_2): zero exactly when the three letters' signed counts agree. -/
def weight (types : List Int) (w : List Nat) : Int × Int :=
  let c := counts types w
  (c.1 - c.2.1, c.2.1 - c.2.2)

/-- The raising operator E_ij on a word: the signed words it reaches. -/
def raise (i j : Nat) (types : List Int) (w : List Nat) : List (List Nat × Int) :=
  (List.range w.length).filterMap fun s =>
    let t := types.getD s 1
    let x := w.getD s 0
    if t = 1 ∧ x = j then some (w.set s i, 1)
    else if t = -1 ∧ x = i then some (w.set s j, -1)
    else none

/-- The image of a word as a vector over the given target words. -/
def asVector (targets : List (List Nat)) (img : List (List Nat × Int)) : List Int :=
  targets.map fun t => (img.filter (fun p => p.1 = t)).foldl (fun acc p => acc + p.2) 0

/-- Rank by Bareiss's fraction-free elimination, whose divisions by the previous pivot are exact, so the entries stay
the matrix's minors (Part 0's `rank`, which does not divide, grows them past the kernel's numerals here). -/
def rankBAux : Nat → Int → List (List Int) → Nat
  | 0, _, _ => 0
  | fuel + 1, prev, rows =>
    match rows.filter (fun r => r.any neZ) with
    | [] => 0
    | r :: rest =>
      let c := (r.findIdx? neZ).getD 0
      let a := r.getD c 0
      1 + rankBAux fuel a (rest.map fun s => List.zipWith (fun x y => (a * x - s.getD c 0 * y) / prev) s r)
def rankB (rows : List (List Int)) : Nat := rankBAux rows.length 1 rows

/-- The words of a given weight. -/
def wordsOfWeight (types : List Int) (wt : Int × Int) : List (List Nat) :=
  (words types.length).filter (fun w => weight types w = wt)

/-- The rows of the raising map on the weight-zero words: each row the images under E_01 and E_12, over the target
words of weights (2, -1) and (-1, 2). -/
def raisingRows (types : List Int) (zero t01 t12 : List (List Nat)) : List (List Int) :=
  zero.map fun w => asVector t01 (raise 0 1 types w) ++ asVector t12 (raise 1 2 types w)

/-- The number of SU(3) invariants, from the weight-zero words and the raising map's rank. -/
def invariantsOf (zero : List (List Nat)) (rows : List (List Int)) : Nat := zero.length - rankB rows

/-- The number of SU(3) invariants on slots of the given orientations. -/
def invariants (types : List Int) : Nat :=
  invariantsOf (wordsOfWeight types (0, 0))
    (raisingRows types (wordsOfWeight types (0, 0)) (wordsOfWeight types (2, -1)) (wordsOfWeight types (-1, 2)))

/-- All choices of orientations on n slots. -/
def typings : Nat → List (List Int)
  | 0 => [[]]
  | n + 1 => (typings n).flatMap fun ts => [1 :: ts, -1 :: ts]

/-- A weight-zero word exists on these slots. -/
def singletExists (types : List Int) : Bool := (words types.length).any (fun w => weight types w = (0, 0))

/-- The excess of triplets over antitriplets. -/
def excess (types : List Int) : Int := types.foldl (· + ·) 0

/-- A lattice word: in every prefix, the letter 0 occurs at least as often as 1, and 1 at least as often as 2. -/
def isLattice (w : List Nat) : Bool :=
  (List.range (w.length + 1)).all fun k =>
    let p := w.take k
    decide (p.count 1 ≤ p.count 0) && decide (p.count 2 ≤ p.count 1)

/-- The lattice words of length n with the three letters equally often: the standard tableaux of the rectangle with
three rows, which count the invariants of n triplets (Schur-Weyl duality with the Pieri rule). -/
def latticeCount (n : Nat) : Nat :=
  ((words n).filter fun w => isLattice w && decide (w.count 0 = w.count 1) && decide (w.count 1 = w.count 2)).length

/-- Valence at color ends, by the raising map's rank: three triplets hold one invariant, four and five none. -/
theorem valence :
    invariants [1, 1, 1] = 1 ∧ invariants [1, 1, 1, 1] = 0 ∧ invariants [1, 1, 1, 1, 1] = 0 := by decide +kernel

/-- Valence by the lattice words: one, none, none, and five for three to six triplets, agreeing with the rank's
count where both are computed. -/
theorem valence_lattice :
    latticeCount 3 = 1 ∧ latticeCount 4 = 0 ∧ latticeCount 5 = 0 ∧ latticeCount 6 = 5 := by decide +kernel

/-- A triplet and an antitriplet hold one invariant: their nine states split as 1 + 8. -/
theorem adjoint_split : invariants [1, -1] = 1 ∧ (words 2).length = 1 + 8 := by decide +kernel

/-- Triality's check in pieces, each a kernel decision of its own (the whole exceeds 3 GB of kernel memory): the orientations of zero to
five slots, the first 63, and the 64 of six slots in eight chunks of eight. -/
theorem triality_head : (((List.range 7).flatMap typings).take 63).all (fun ts => !singletExists ts || decide (excess ts % 3 = 0)) = true := by decide +kernel
theorem triality_0 : ((((List.range 7).flatMap typings).drop 63).take 8).all (fun ts => !singletExists ts || decide (excess ts % 3 = 0)) = true := by decide +kernel
theorem triality_1 : (((((List.range 7).flatMap typings).drop 63).drop 8).take 8).all (fun ts => !singletExists ts || decide (excess ts % 3 = 0)) = true := by decide +kernel
theorem triality_2 : ((((((List.range 7).flatMap typings).drop 63).drop 8).drop 8).take 8).all (fun ts => !singletExists ts || decide (excess ts % 3 = 0)) = true := by decide +kernel
theorem triality_3 : (((((((List.range 7).flatMap typings).drop 63).drop 8).drop 8).drop 8).take 8).all (fun ts => !singletExists ts || decide (excess ts % 3 = 0)) = true := by decide +kernel
theorem triality_4 : ((((((((List.range 7).flatMap typings).drop 63).drop 8).drop 8).drop 8).drop 8).take 8).all (fun ts => !singletExists ts || decide (excess ts % 3 = 0)) = true := by decide +kernel
theorem triality_5 : (((((((((List.range 7).flatMap typings).drop 63).drop 8).drop 8).drop 8).drop 8).drop 8).take 8).all (fun ts => !singletExists ts || decide (excess ts % 3 = 0)) = true := by decide +kernel
theorem triality_6 : ((((((((((List.range 7).flatMap typings).drop 63).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).take 8).all (fun ts => !singletExists ts || decide (excess ts % 3 = 0)) = true := by decide +kernel
theorem triality_7 : ((((((((((List.range 7).flatMap typings).drop 63).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).drop 8).all (fun ts => !singletExists ts || decide (excess ts % 3 = 0)) = true := by decide +kernel

/-- Triality: on up to six slots, a color singlet exists only when the excess of triplets is a multiple of three. -/
theorem triality :
    ((List.range 7).flatMap typings).all (fun ts => !singletExists ts || decide (excess ts % 3 = 0)) = true :=
  all_of_take_drop 63 _ _ triality_head (all_of_take_drop 8 _ _ triality_0 (all_of_take_drop 8 _ _ triality_1 (all_of_take_drop 8 _ _ triality_2 (all_of_take_drop 8 _ _ triality_3 (all_of_take_drop 8 _ _ triality_4 (all_of_take_drop 8 _ _ triality_5 (all_of_take_drop 8 _ _ triality_6 (triality_7))))))))

theorem main :
    (invariants [1, 1, 1] = 1 ∧ invariants [1, 1, 1, 1] = 0 ∧ invariants [1, 1, 1, 1, 1] = 0) ∧
    (latticeCount 3 = 1 ∧ latticeCount 4 = 0 ∧ latticeCount 5 = 0 ∧ latticeCount 6 = 5) ∧
    (invariants [1, -1] = 1 ∧ (words 2).length = 1 + 8) ∧
    ((List.range 7).flatMap typings).all (fun ts => !singletExists ts || decide (excess ts % 3 = 0)) = true :=
  ⟨valence, valence_lattice, adjoint_split, triality⟩

end Color

end ChainTheory
