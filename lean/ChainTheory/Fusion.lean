import ChainTheory.Algebra

/- ChainTheory.Fusion: Part P, fusion: where the slots and the states of qudits agree.
   Checks the fourth outcome in Sec. S13 (Generations), fusion, which describes two qubits as one ququart. -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part P. Fusion: slots and states, the fused pair, and the singlet epsilon_4 -/

/-!
What this part checks:
(P1) Among the multisets of two to five dimensions from 2 to 16, the slots' sum equals the states' product only for
  {2, 2}: two qubits fused into a ququart is the one fusion whose slots and states agree, 2 + 2 = 2 x 2 = 4, with
  bits 2 = log_2 4.
(P2) The fused pair. Two qubit pairs |omega_2>|omega_2>, each end regrouped with the other pair's end on its side into
  one ququart end, are the ququart pair |omega_4>, entry for entry; its coefficient matrix is the identity, so its four
  Schmidt weights are equal and its entropy is ln 4 = 2 ln 2: fusion keeps every count.
(P3) Fusion does not supply epsilon_4's levels: the singlet epsilon_4 of four ququarts has Schmidt rank 6 across each of the
  three 2|2 splits, while two qubit singlets epsilon_2, on (A, B) and on (C, D), each ququart's on its first
  qubit, have ranks 1, 4, 4.
What rests on the Supplement: that fusion is a description, exchanging no end; which singlets the ququart net's ququarts are in. This
part's main theorem depends on Part 0 alone.
-/

namespace Fusion

/-- The largest dimension in scope. -/
def maxDim : Nat := 16
/-- Slots and states agree: a list's sum equals its product. -/
def sumEqProd (l : List Nat) : Bool := l.foldl (· + ·) 0 == l.foldl (· * ·) 1
/-- Nondecreasing lists of k dimensions from lo to `maxDim` (the multisets). -/
def dimLists : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | lo, k + 1 => ((List.range (maxDim + 1 - lo)).map (· + lo)).flatMap fun x =>
      (dimLists x k).map fun l => x :: l
/-- The number of those multisets, of k more dimensions from lo, whose sum with s equals their product with p, counted
without listing them. -/
def countSumProd : Nat → Nat → Nat → Nat → Nat
  | 0, _, s, p => if s == p then 1 else 0
  | k + 1, lo, s, p => ((List.range (maxDim + 1 - lo)).map (· + lo)).foldl
      (fun acc x => acc + countSumProd k x (s + x) (p * x)) 0

/-- Of the 120 pairs, only {2, 2}. -/
theorem slots_states_two : (dimLists 2 2).length = 120 ∧ (dimLists 2 2).filter sumEqProd = [[2, 2]] := by
  decide +kernel
theorem slots_states_three : countSumProd 3 2 0 1 = 0 := by decide +kernel
theorem slots_states_four : countSumProd 4 2 0 1 = 0 := by decide +kernel
theorem slots_states_five : countSumProd 5 2 0 1 = 0 := by decide +kernel

/-- Two qubit pairs (a1, b1) and (a2, b2), regrouped: the ququart ends (a1 a2) = 2 a1 + a2 and (b1 b2), entry i j at
4 i + j. -/
def fusedPair : List Int := (List.range 16).map fun p =>
  (if p / 4 / 2 = p % 4 / 2 then 1 else 0) * (if p / 4 % 2 = p % 4 % 2 then 1 else 0)
/-- The ququart pair |omega_4>, unnormalized. -/
def quartPair : List Int := (List.range 16).map fun p => if p / 4 = p % 4 then 1 else 0
/-- A vector over |i j> as its 4 x 4 coefficient matrix. -/
def coeff (v : List Int) : Mat Int := (List.range 4).map fun i => (List.range 4).map fun j => v.getD (4 * i + j) 0

/-- The fused pair is the ququart pair, its coefficient matrix C has C C^T = 1, so its four Schmidt weights are equal,
and slots, states and bits agree: 2 + 2 = 2 * 2 = 4 = 2^2. -/
theorem fused_pair :
    fusedPair = quartPair ∧ Mat.mulZ (coeff fusedPair) (Mat.transposeZ (coeff fusedPair)) = coeff quartPair ∧
    (2 + 2 = 4 ∧ 2 * 2 = 4 ∧ 2 ^ 2 = 4) := by decide +kernel

/-- The number of inversions of a list. -/
def inversions (l : List Nat) : Nat :=
  ((List.range l.length).flatMap fun i =>
    (List.range l.length).filter fun j => decide (i < j) && decide (l.getD j 0 < l.getD i 0)).length
/-- epsilon on four ququart indices: the sign of the permutation, zero where an index repeats. -/
def tieQuquart (a b c d : Nat) : Int :=
  let l := [a, b, c, d]
  if allPairs (fun _ => true) (fun x y => x != y) l then (if inversions l % 2 = 0 then 1 else -1) else 0
/-- epsilon_2 on two qubits. -/
def tieQubit (a b : Nat) : Int := if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0
/-- Two qubit singlets on four ququarts, epsilon_2 on (A, B) and on (C, D), each ququart index 2 q + q' with its singlet on its first qubit
q, its second qubit q' at zero. -/
def tieQubits (a b c d : Nat) : Int :=
  if a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0 then tieQubit (a / 2) (b / 2) * tieQubit (c / 2) (d / 2) else 0
/-- A state of four ququarts across a 2|2 split as a 16 x 16 matrix: split 0 is AB|CD, 1 is AC|BD, 2 is AD|BC. -/
def splitMatrix (T : Nat → Nat → Nat → Nat → Int) (s : Nat) : Mat Int :=
  (List.range 16).map fun r => (List.range 16).map fun c =>
    if s = 0 then T (r / 4) (r % 4) (c / 4) (c % 4)
    else if s = 1 then T (r / 4) (c / 4) (r % 4) (c % 4)
    else T (r / 4) (c / 4) (c % 4) (r % 4)

/-- epsilon_4's Schmidt ranks across the three 2|2 splits, against those of two qubit singlets. -/
theorem tie_ranks :
    [0, 1, 2].map (fun s => rank (splitMatrix tieQuquart s)) = [6, 6, 6] ∧
    [0, 1, 2].map (fun s => rank (splitMatrix tieQubits s)) = [1, 4, 4] := by decide +kernel

theorem main :
    (dimLists 2 2).filter sumEqProd = [[2, 2]] ∧ countSumProd 3 2 0 1 = 0 ∧ countSumProd 4 2 0 1 = 0 ∧
    countSumProd 5 2 0 1 = 0 ∧ fusedPair = quartPair ∧
    [0, 1, 2].map (fun s => rank (splitMatrix tieQuquart s)) = [6, 6, 6] ∧
    [0, 1, 2].map (fun s => rank (splitMatrix tieQubits s)) = [1, 4, 4] :=
  ⟨slots_states_two.2, slots_states_three, slots_states_four, slots_states_five, fused_pair.1, tie_ranks.1,
    tie_ranks.2⟩

end Fusion

end ChainTheory
