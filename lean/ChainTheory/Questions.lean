import ChainTheory.Letters
import ChainTheory.Color

/- ChainTheory.Questions: Part S, closed chains of answers, the ring of three, a flip as a swap.
   Checks Sec. S20 (Quarks, Lemma "Three unbiased questions"), Sec. S4 (Measurement), and Sec. S13 (Generations). -/

set_option autoImplicit false

namespace ChainTheory
namespace Lines

open QM (Cyc CMat)

/-! ## Three unbiased questions (Lemma "Three unbiased questions") -/

/-- sqrt 3 i in Z[zeta_12]: 2 w + 1. -/
def r3i : Cyc := Cyc.add Cyc.one (Cyc.add (Cyc.root 3 1) (Cyc.root 3 1))
/-- 27 times the closed chain of three answers, Tr P_a P_b P_c. -/
def chain3 (P Q S : CMat) : Cyc := trC (QM.mmul (QM.mmul P Q) S)

/-- `three_questions` for one basis at the start of the chain (each its own kernel decision, for the memory's sake). -/
def three_questions_from (a : Nat × Nat) : Bool :=
  bases.all fun b => bases.all fun c =>
      (a == b || b == c || a == c) ||
      ([Cyc.ofInt 1, Cyc.ofInt (-1)].any fun s =>
        (colors a).all fun P => (colors b).all fun Q => (colors c).all fun S =>
          let z := chain3 P Q S
          z == Cyc.mul s (Cyc.mul (Cyc.ofInt 3) r3i)
            || Cyc.mul (Cyc.ofInt 2) z == Cyc.add (Cyc.ofInt 9) (Cyc.mul s (Cyc.mul (Cyc.ofInt (-3)) r3i)))
theorem three_questions_0 : three_questions_from (0, 1) = true := by decide +kernel
theorem three_questions_1 : three_questions_from (1, 0) = true := by decide +kernel
theorem three_questions_2 : three_questions_from (1, 1) = true := by decide +kernel
theorem three_questions_3 : three_questions_from (1, 2) = true := by decide +kernel
/-- Lemma "Three unbiased questions" (i): for any three of the four bases in either order, and any answers, a closed chain of three
is +-i/(3 sqrt 3), so 27 z = +-3 sqrt 3 i, or (1 -+ i/sqrt 3)/6, so 54 z = 9 -+ 3 sqrt 3 i, the phases +-90 and -+30
degrees. Within one order of the bases, the two phases have opposite signs. -/
theorem three_questions : bases.all three_questions_from = true := by
  simp only [bases, List.all_cons, List.all_nil, three_questions_0, three_questions_1, three_questions_2, three_questions_3, Bool.and_true]

/-- Lemma "Three unbiased questions" (i), two answers: a closed chain of two is 1/3 (nine times it is 3), so its phase is zero;
and (ii): the answers to one question add up to one. -/
theorem two_questions :
    (bases.all fun a => bases.all fun b => (a == b) ||
      (colors a).all fun P => (colors b).all fun Q => trC (QM.mmul P Q) == Cyc.ofInt 3) = true
    ∧ (bases.all fun a => (colors a).foldl QM.addM (QM.zeroM 3 3) == QM.scale 3 (QM.ident 3)) = true := by
  decide +kernel

/-- `three_questions_kept` for one basis at the start of the chain (each its own kernel decision, for the memory's sake). -/
def three_questions_kept_from (p : Nat × Nat) : Bool :=
  letters.all fun q => letters.all fun r =>
      let a := (p.2 * q.1) % 3; let b := (p.1 * q.2) % 3; let c := (2 * a + 2 * b) % 3
      -- r names the operator D with A B = w^a D and B A = w^b D, so -(A B + B A) = w^c D, a, b, c the three different values
      a == b || !(r == ((p.1 + q.1) % 3, (p.2 + q.2) % 3)) ||
        (Cyc.mul (Cyc.ofInt (-1)) (Cyc.add (Cyc.root 3 a) (Cyc.root 3 b)) == Cyc.root 3 c
        && (List.range 3).all fun x => (List.range 3).all fun y => (List.range 3).all fun s =>
          !(s == (x + y + 2 * c) % 3) ||
          -- 27 z = +-3 sqrt 3 i, one sign for all nine
          (if (a + 2 * b) % 3 = 1 then
            chain3 (answer (d3 p.1 p.2) x) (answer (d3 q.1 q.2) y) (answer (d3 r.1 r.2) s) == Cyc.mul (Cyc.ofInt (-3)) r3i
          else chain3 (answer (d3 p.1 p.2) x) (answer (d3 q.1 q.2) y) (answer (d3 r.1 r.2) s) == Cyc.mul (Cyc.ofInt 3) r3i))
theorem three_questions_kept_0 : three_questions_kept_from (0, 1) = true := by decide +kernel
theorem three_questions_kept_1 : three_questions_kept_from (1, 0) = true := by decide +kernel
theorem three_questions_kept_2 : three_questions_kept_from (1, 1) = true := by decide +kernel
theorem three_questions_kept_3 : three_questions_kept_from (1, 2) = true := by decide +kernel
/-- Lemma "Three unbiased questions" (iii) and (iv): let A and B be operators that do not commute, with A B = l B A, and let the third
answer be the value x y of the operator -(A B + B A), here l^2 B A. For every x and y, the chain of the three answers is the one that the
reflection keeps, z = +-i/(3 sqrt 3), with one sign for all nine, the sign of the order. On epsilon, the amplitude is (1/3 - z)/6
(`two_ends_mean`), so the nine add up to (2 + w)/3 or (2 + w*)/3 (`nine_answers`). A runs over one operator of each basis. -/
theorem three_questions_kept : bases.all three_questions_kept_from = true := by
  simp only [bases, List.all_cons, List.all_nil, three_questions_kept_0, three_questions_kept_1, three_questions_kept_2, three_questions_kept_3, Bool.and_true]

/-- The operator that `three_questions_kept` names: A B = w^a D and B A = w^b D, with D the operator of the summed labels. -/
theorem product_letter :
    (letters.all fun p => letters.all fun q => (List.range 3).all fun i => (List.range 3).all fun j =>
      let D := d3 ((p.1 + q.1) % 3) ((p.2 + q.2) % 3)
      QM.get (QM.mmul (d3 p.1 p.2) (d3 q.1 q.2)) i j == Cyc.mul (Cyc.root 3 ((p.2 * q.1) % 3)) (QM.get D i j)) = true := by
  decide +kernel

/-- The sum over the nine answers: six times the amplitude is 1/3 - z each, so 27 * 6 times the sum is 9 (9 - 27 z), and that is
27 * 6 times (2 + w)/3 for 27 z = -3 sqrt 3 i, and (2 + w*)/3 for the other sign. -/
theorem nine_answers :
    Cyc.mul (Cyc.ofInt 9) (Cyc.add (Cyc.ofInt 9) (Cyc.mul (Cyc.ofInt 3) r3i)) = Cyc.mul (Cyc.ofInt 54) (Cyc.add (Cyc.ofInt 2) (Cyc.root 3 1))
    ∧ Cyc.mul (Cyc.ofInt 9) (Cyc.add (Cyc.ofInt 9) (Cyc.mul (Cyc.ofInt (-3)) r3i)) = Cyc.mul (Cyc.ofInt 54) (Cyc.add (Cyc.ofInt 2) (Cyc.root 3 2)) := by
  decide +kernel

/-- Lemma "Three unbiased questions" (iv), the numbers: the thirds (2 + w)/3 and (2 + w*)/3 add up to one. -/
theorem two_orders_one :
    Cyc.add (Cyc.add (Cyc.ofInt 2) (Cyc.root 3 1)) (Cyc.add (Cyc.ofInt 2) (Cyc.root 3 2)) = Cyc.ofInt 3 := by
  decide +kernel

/-! ## The turn round a site, a ring of three, and the ends of a ququart -/

def eps3 (i j k : Nat) : Int :=
  if (i, j, k) ∈ [(0, 1, 2), (1, 2, 0), (2, 0, 1)] then 1 else if (i, j, k) ∈ [(0, 2, 1), (2, 1, 0), (1, 0, 2)] then -1 else 0
def sumZ (n : Nat) (f : Nat → Int) : Int := (List.range n).foldl (fun s i => s + f i) 0
def all (n : Nat) (f : Nat → Bool) : Bool := (List.range n).all f

/-- Lemma "A ring is one site" (i): from its three legs, a singlet ring of three full qutrits is one full qutrit. -/
theorem ring_is_a_site :
    (all 3 fun a => all 3 fun b => all 3 fun c =>
      (sumZ 3 fun p => sumZ 3 fun q => sumZ 3 fun r => eps3 a r p * eps3 b p q * eps3 c q r) == eps3 a b c) = true := by
  decide +kernel

/-- Lemma "A ring is one site" (ii), (iii), the counts: a step from each of three qutrits to the next leaves 3 of the 27 words and
moves the other 24 in 8 rounds of three, so it has each of the values w and w* on 8 states, and one on 3 + 8 = 11. -/
theorem step_counts :
    let ws := (List.range 27).map fun n => (n / 9, n / 3 % 3, n % 3)
    (ws.filter fun t => (t.2.1, t.2.2, t.1) == t).length = 3 ∧ (27 - 3) / 3 = 8 ∧ 3 + 8 = 11 ∧ 11 = 1 + 10
      ∧ (ws.all fun t => (fun u => (u.2.1, u.2.2, u.1)) ((fun u => (u.2.1, u.2.2, u.1)) (t.2.1, t.2.2, t.1)) == t) = true := by
  decide +kernel

/-- Lemma "A ring is one site" (iv): of the parts 1, 8, 8, 10 that every common change of basis keeps, only one and an eight make nine. -/
theorem nine_is_one_and_eight :
    ([0, 1].flatMap fun a => [0, 1, 2].flatMap fun b => [0, 1].filterMap fun c =>
      if 1 * a + 8 * b + 10 * c = 9 then some (a, b, c) else none) = [(1, 1, 0)] := by decide +kernel

/-- The sign of a list of four levels, epsilon at a ququart. -/
def eps4 (i j k l : Nat) : Int :=
  let v := [i, j, k, l]
  (List.range 4).foldl (fun s a => (List.range a).foldl (fun s b =>
    let x := v.getD b 0; let y := v.getD a 0
    if x = y then 0 else if y < x then -s else s) s) 1

/-- Lemma "The ends of a full site" (i) at d = 4: the coefficient of each entry W_pq in the sum of W over the four ends is that
of its trace. -/
theorem ends_add_up_4 :
    (all 4 fun i => all 4 fun j => all 4 fun k => all 4 fun l => all 4 fun p => all 4 fun q =>
      (if i = p then eps4 q j k l else 0) + (if j = p then eps4 i q k l else 0) + (if k = p then eps4 i j q l else 0)
        + (if l = p then eps4 i j k q else 0) == (if p = q then eps4 i j k l else 0)) = true := by decide +kernel

/-- Lemma "The ends of a full site" (i) at d = 4, the overlap: two ends of a ququart whose other two are not measured have twice the
identity less twice the exchange, so operators W* and W without a trace at two ends give (0 - 4)/12 = -1/3 = -1/(d - 1). -/
theorem two_ends_4 :
    (all 4 fun i => all 4 fun j => all 4 fun p => all 4 fun q =>
      (sumZ 4 fun k => sumZ 4 fun l => eps4 i j k l * eps4 p q k l)
        == 2 * ((if i = p ∧ j = q then 1 else 0) - (if i = q ∧ j = p then 1 else 0))) = true
    ∧ (sumZ 4 fun i => sumZ 4 fun j => sumZ 4 fun k => sumZ 4 fun l => eps4 i j k l * eps4 i j k l) = 24 := by
  decide +kernel

/-- Lemma "What a hub lets through" (iii): a turn takes d - Re Tr W of the d ways of a pair: all three for the eight octet states, none for
the singlet ring. -/
theorem ways_of_a_turn :
    (letters.all fun p => trC (d3 p.1 p.2) == Cyc.zero) = true ∧ trC (d3 0 0) = Cyc.ofInt 3 := by decide +kernel

/-! ## A flip is a swap with its W (Lemma "A flip is a swap with its $W$") -/

def e2 : CMat := [[.zero, .one], [.ofInt (-1), .zero]]
def d2 (a b : Nat) : CMat := Mat.tabulate 2 2 fun i j => if i = (j + a) % 2 then Cyc.root 2 ((b * j) % 2) else Cyc.zero
def pairs2 : List CMat := [d2 0 0, d2 0 1, d2 1 0, d2 1 1]

/-- Lemma "A flip is a swap with its $W$" (i), (iii): a line (a ket, b bra) with any turn U, a pair of two kets epsilon V, and a find of b
with c as any pair W leave on a and d the product of the three, whole, so a full pair of two kets, for all 64 choices; its square norm says
the chance: (1/2)^3 Tr = 1/4. -/
theorem flip_is_swap :
    (pairs2.all fun U => pairs2.all fun V => pairs2.all fun W =>
      let P := QM.mmul (QM.mmul U W) (QM.mmul e2 V)
      QM.mmul P (QM.adj P) == QM.ident 2 && trC (QM.mmul P (QM.adj P)) == Cyc.ofInt 2) = true := by decide +kernel

/-- Lemma "A flip is a swap with its $W$" (v), at a qubit: two like ends have a state that every common turn keeps, epsilon: A epsilon A^T
is epsilon, entry by entry, for det A = 1. -/
theorem like_ends_qubit (a b c d : Int) (h : a * d - b * c = 1) :
    (a * b - b * a = 0) ∧ (a * d - b * c = 1) ∧ (c * b - d * a = -1) ∧ (c * d - d * c = 0) := by
  refine ⟨by grind, h, by grind, by grind⟩

/-- Lemma "A flip is a swap with its $W$" (v), at a qutrit: two like ends have none, by Part H's count of invariants. -/
theorem like_ends_qutrit : Color.invariants [1, 1] = 0 := by decide +kernel

end Lines
end ChainTheory
