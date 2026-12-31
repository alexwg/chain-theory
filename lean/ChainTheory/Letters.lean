import ChainTheory.Sites

/- ChainTheory.Letters: Part S, the eight operators of a qutrit without a trace (`letter` in the names here) as numbers: one question, four bases.
   Checks Sec. S20 (Quarks) and Sec. S15 (Couplings, Lemma "Three operators at one site"). -/

set_option autoImplicit false

namespace ChainTheory
namespace Lines

open QM (Cyc CMat)

/-! ## The displacements of a qutrit as numbers: one question, four bases -/

/-- X^a Z^b at a qutrit over Z[zeta_12]. -/
def d3 (a b : Nat) : CMat :=
  Mat.tabulate 3 3 fun i j => if i = (j + a) % 3 then Cyc.root 3 ((b * j) % 3) else Cyc.zero
def trC (A : CMat) : Cyc := Cyc.sum ((List.range A.length).map fun i => QM.get A i i)
/-- The eight operators without a trace. -/
def letters : List (Nat × Nat) := [(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
def pow3 (A : CMat) : Nat → CMat | 0 => QM.ident 3 | n + 1 => QM.mmul A (pow3 A n)

/-- Two measurements with the operators A and B at two ends of a full qutrit share something: Tr A^m Tr B^n - Tr A^m B^n is not zero for
some powers m, n that are not the identity (`two_ends_mean`). -/
def share (A B : CMat) : Bool :=
  [1, 2].any fun m => [1, 2].any fun n =>
    !(Cyc.mul (trC (pow3 A m)) (trC (pow3 B n)) == trC (QM.mmul (pow3 A m) (pow3 B n)))
/-- B is A, or A undone, up to a phase: its entries sit and turn as those of A or of A^2 do. -/
def sameQuestion (p q : Nat × Nat) : Bool := q == p || q == ((2 * p.1) % 3, (2 * p.2) % 3)

/-- Lemma "One record, one question" (ii): of the 64 pairs of operators, 16 share something, and these are just the pairs that ask one
question. -/
theorem one_question :
    (letters.all fun p => letters.all fun q => share (d3 p.1 p.2) (d3 q.1 q.2) == sameQuestion p q) = true
      ∧ (letters.flatMap fun p => letters.filter fun q => sameQuestion p q).length = 16
      ∧ letters.length * letters.length = 64 := by decide +kernel

/-- Three times the projector on the answer s of the operator A: 1 + w^-s A + w^-2s A^2. -/
def answer (A : CMat) (s : Nat) : CMat :=
  (List.range 3).foldl (fun S m => QM.addM S
    ((pow3 A m).map (·.map (Cyc.mul (Cyc.root 3 ((2 * s * m) % 3)))))) (QM.zeroM 3 3)
/-- The four unbiased bases of a qutrit, the bases of its measurements (Lemma "The measurement of a body"), by one operator each. -/
def bases : List (Nat × Nat) := [(0, 1), (1, 0), (1, 1), (1, 2)]
def colors (q : Nat × Nat) : List CMat := (List.range 3).map (answer (d3 q.1 q.2))

/-- Lemma "A label or a color" (ii), `another color of the measurement's basis`: each of the eight operators carries each color of each of
the four bases into a color of the same basis (nine times both sides). -/
theorem colors_stay :
    (letters.all fun p => bases.all fun q => (colors q).all fun P =>
      let D := d3 p.1 p.2
      (colors q).contains (QM.mmul (QM.mmul (QM.adj D) P) D)) = true := by decide +kernel

/-- This needs the measurement's basis to be one of the four: with the colors (|0> + |1>), (|0> - |1>), |2>, the shift
carries the first into none of the three. -/
theorem colors_leave :
    let v : List CMat := [[[.one, .one, .zero], [.one, .one, .zero], [.zero, .zero, .zero]],
      [[.one, .ofInt (-1), .zero], [.ofInt (-1), .one, .zero], [.zero, .zero, .zero]],
      [[.zero, .zero, .zero], [.zero, .zero, .zero], [.zero, .zero, .ofInt 2]]]
    v.contains (QM.mmul (QM.mmul (QM.adj (d3 1 0)) (v.getD 0 [])) (d3 1 0)) = false := by decide +kernel

/-- Two different operators differ by their order alone: R D = l D R with l^3 = 1, and l = 1 just when they share a basis. -/
theorem letters_order :
    (letters.all fun p => letters.all fun q =>
      let l := Cyc.root 3 ((p.2 * q.1 + 2 * p.1 * q.2) % 3)
      QM.mmul (d3 p.1 p.2) (d3 q.1 q.2) == (QM.mmul (d3 q.1 q.2) (d3 p.1 p.2)).map (·.map (Cyc.mul l))) = true := by
  decide +kernel

/-- The six words of epsilon with their signs, and the value of A, B, C at the three ends, by contraction of the state with itself
(no formula used). -/
def epsWords : List ((Nat × Nat × Nat) × Int) :=
  [((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)]
def onEps (A B C : CMat) : Cyc := Cyc.sum (epsWords.flatMap fun x => epsWords.map fun y =>
  Cyc.mul (Cyc.ofInt (x.2 * y.2)) (Cyc.mul (QM.get A x.1.1 y.1.1)
    (Cyc.mul (QM.get B x.1.2.1 y.1.2.1) (QM.get C x.1.2.2 y.1.2.2))))

/-- Lemma "Three operators at one site" (ii) on the full qutrit's state itself, for all 48 ordered pairs of operators with l not one: if C
undoes AB, six times the value is 3 + 3 l*, and if C undoes AB + BA, it is 3. So the hypotheses of `three_letters_order` are met. -/
theorem three_letters_checked :
    (letters.all fun p => letters.all fun q =>
      let e := (p.2 * q.1 + 2 * p.1 * q.2) % 3
      let A := d3 p.1 p.2; let B := d3 q.1 q.2
      let ab := QM.mmul A B; let ba := QM.mmul B A
      e == 0 || (onEps A B (QM.adj ab) == Cyc.add (Cyc.ofInt 3) (Cyc.mul (Cyc.ofInt 3) (Cyc.root 3 (2 * e % 3)))
        && onEps A B (QM.adj (QM.addM ab ba)) == Cyc.ofInt 3 && ab == ba.map (·.map (Cyc.mul (Cyc.root 3 e))))) = true
    ∧ (letters.flatMap fun p => letters.filter fun q => (p.2 * q.1 + 2 * p.1 * q.2) % 3 != 0).length = 48 := by
  decide +kernel

end Lines
end ChainTheory
