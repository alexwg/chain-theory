import ChainTheory.Steps

/- ChainTheory.Passings: Part S, passings, in at one end and out at another, one swap on one record, what the ends show.
   Checks Sec. S1 (Postulate), Sec. S15 (Couplings), Sec. S20 (Quarks), and Sec. S4 (Measurement). -/

set_option autoImplicit false

namespace ChainTheory
namespace Passings

open Lean.Grind
open Rules (sum sum_const sum_mul sum_congr num)
open Lines (M3 T3 s3 tr eps pair at1 at2 at3 oneWay)

section
variable {K : Type} [CommRing K]

/-! ## Passings (Lemma "Passings") -/

/-- Lemma "Passings" (i), (ii): a part open in k ways alike is the ket sum |ii>/root k, at the amplitude a with k a a = 1, and a number that
runs through it takes each way at unit weight. The overlaps are 1 with itself, q = k a with the ket of unit weights, where q q = k, and k of
the latter with itself. With the chance c = a a of each way, so k c = 1, these are the sums of c to the powers 1, 1/2, and 0. -/
theorem passings (k : Nat) (a : K) (h : num k * (a * a) = 1) :
    sum k (fun _ => a * a) = 1 ∧ (sum k fun _ => a * 1) * (sum k fun _ => a * 1) = num k ∧ sum k (fun _ => (1 : K) * 1) = num k := by
  refine ⟨by rw [sum_const, h], ?_, by rw [sum_const]; grind⟩
  rw [sum_const]
  calc num k * (a * 1) * (num k * (a * 1)) = num k * (num k * (a * a)) := by grind
    _ = num k := by rw [h]; grind
/-- (iii): one unit, on one link at a time, has the ways of the links together: their numbers d_a d_b add. -/
def waysOf : List (Nat × Nat) → List (Nat × Nat × Nat)
  | [] => []
  | (a, b) :: ls => ((List.range a).flatMap fun i => (List.range b).map fun j => (ls.length, i, j)) ++ waysOf ls
theorem ways_of_links : ∀ ls : List (Nat × Nat), (waysOf ls).length = (ls.map fun l => l.1 * l.2).sum
  | [] => rfl
  | (a, b) :: ls => by
    have h : ((List.range a).flatMap fun i => (List.range b).map fun j => (ls.length, i, j)).length = a * b := by
      simp [List.length_flatMap, List.map_const']
    simp only [waysOf, List.length_append, h, ways_of_links ls, List.map_cons, List.sum_cons]

/-! ## In at one end, out at another (Lemma "In at one end, out at another") at a qutrit -/

/-- Tr B* A, with the bra of B by its entries Bb. -/
def amp (Bb A : M3 K) : K := s3 fun p => s3 fun q => Bb p q * A p q
/-- Lemma "In at one end, out at another" (i) at d = 3: an operator A in at the first end and B out at the same end has the amplitude 2 Tr
B*A of 6, so Tr B*A/3; out at either other end, - Tr B*A of 6, so -1/2 of it. (At d = 4, `Lines.two_ends_4` gives -1/3.) -/
theorem in_out (Bb A : M3 K) (hA : tr A = 0) :
    pair (at1 Bb eps) (at1 A eps) = 2 * amp Bb A ∧ pair (at2 Bb eps) (at1 A eps) = - amp Bb A
      ∧ pair (at3 Bb eps) (at1 A eps) = - amp Bb A := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [pair, at1, at2, at3, eps, amp, tr, s3] at * <;> grind
/-- Lemma "In at one end, out at another" (ii): keep only the turns that go one way, which is a third of `oneWay`. The amplitude at the ends
1, 2, 3 is then 3 Tr B*A of 18, so (1/2) Tr B*A/3, times 1, w*, and w: each end on adds one step, whatever the two operators are. -/
theorem in_out_one_way (w : K) (hw : 1 + w + w * w = 0) (Bb A : M3 K) (hA : tr A = 0) (hB : tr Bb = 0) :
    pair (at1 Bb eps) (oneWay w A) = 3 * amp Bb A ∧ pair (at2 Bb eps) (oneWay w A) = w * w * (3 * amp Bb A)
      ∧ pair (at3 Bb eps) (oneWay w A) = w * (3 * amp Bb A) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [pair, oneWay, at1, at2, at3, eps, amp, tr, s3] at * <;> grind

/-! ## One swap on one record (Lemma "One swap on one record") -/

/-- Lemma "One swap on one record": with z = e^(i t) and z' its conjugate, the sums of both orders are 1 - z at the made link, where the
qubit turns by a half, and 1 + z' at the label. They multiply to z' - z, which is -2 i sin t; without a turn (z = 1) it is none, and the two
ways, z and z', add up to none. Without the qubit's turn they are 1 + z and 1 + z', and the product is |1 + z|^2 = 2 + z + z', which is 4
cos^2(t/2). -/
theorem one_swap_one_record (z z' : K) (h : z * z' = 1) :
    (1 - z) * (1 + z') = z' - z ∧ (z' - z) + (z - z') = 0 ∧ ((1 - 1) * (1 + 1) : K) = 0 ∧ (1 + z) * (1 + z') = 2 + z + z' := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Lemma "An order without a way" (iii): the eight shifts of an octet ring add up to 9 p - 1, where p is the chance of the state in which
nothing records the answers. Between p = 0 and p = 1, their mean lies between -1/8 and 1. (Over the rationals.) -/
theorem open_shifts (p : Rat) (h0 : 0 ≤ p) (h1 : p ≤ 1) : -(1 / 8) ≤ (9 * p - 1) / 8 ∧ (9 * p - 1) / 8 ≤ 1 := by
  constructor <;> grind
end

/-- Lemma "An order without a way" (i), (ii): on the nine labels of a pair, a turn by a label v that is not the identity's moves every
label, three times over it moves none, so the nine fall into three rounds of three; and the nine turns take each label once to each label,
so the nine shifts add up to the matrix of ones, 9 times the projector on the uniform state. -/
theorem nine_shifts :
    let ls := (List.range 9).map fun n => (n / 3, n % 3)
    let turn := fun (v k : Nat × Nat) => ((k.1 + v.1) % 3, (k.2 + v.2) % 3)
    (ls.all fun v => v == (0, 0) || ls.all fun k => !(turn v k == k) && turn v (turn v (turn v k)) == k) = true
      ∧ (ls.all fun k => ls.all fun m => (ls.filter fun v => turn v k == m).length == 1) = true := by decide +kernel

open QM (Cyc) in
/-- Lemma "The parts of a swap" (iii), its numbers, d^2 |1 + Tr W/d|^2: 4 without a turn, 1 for a shift, 4 for a shift, a clock, and what
undoes them in this order, and with the first two exchanged 1 at a qutrit and 0 at a qubit. -/
theorem order_of_labels :
    let size := fun (d : Nat) (W : QM.CMat) => let s := Cyc.add (Cyc.ofInt d) (Lines.trC W); Cyc.mul (Cyc.conj s) s
    let X := Lines.d3 1 0; let Z := Lines.d3 0 1; let x := Lines.d2 1 0; let z := Lines.d2 0 1
    let m := QM.mmul; let a := QM.adj
    size 3 (Lines.d3 0 0) = Cyc.ofInt (9 * 4) ∧ size 3 X = Cyc.ofInt (9 * 1)
      ∧ size 3 (m (m X Z) (a (m X Z))) = Cyc.ofInt (9 * 4) ∧ size 3 (m (m Z X) (a (m X Z))) = Cyc.ofInt (9 * 1)
      ∧ size 2 (m (m x z) (a (m x z))) = Cyc.ofInt (4 * 4) ∧ size 2 (m (m z x) (a (m x z))) = Cyc.ofInt 0 := by decide +kernel

/-! ## No end shows which way a turn goes (Lemma "A turn at a full qutrit" (iv)) -/

/-- Numbers x + y w with w a third of a turn, as pairs: sum, product, conjugate, and the powers of w. -/
def addW (a b : Int × Int) : Int × Int := (a.1 + b.1, a.2 + b.2)
def mulW (a b : Int × Int) : Int × Int := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1 - a.2 * b.2)
def conjW (a : Int × Int) : Int × Int := (a.1 - a.2, -a.2)
def turnW (s : Int) (e : Nat) : Int × Int := if e % 3 = 0 then (s, 0) else if e % 3 = 1 then (0, s) else (-s, -s)
def sumW (l : List (Int × Int)) : Int × Int := l.foldl addW (0, 0)
/-- Epsilon's entry at the levels i, j, k. -/
def sign3 (i j k : Nat) : Int :=
  if i = j ∨ j = k ∨ i = k then 0 else if (j + 3 - i) % 3 = 1 then 1 else -1
/-- The amplitudes of the turn W = X^a Z^b going one way round, W at the three ends with the factors 1, w^(2 v), w^v; v = 1 and 2 are the
two ways. W takes the level q to q + a with the phase w^(b q). -/
def wayAt (v a b i j k : Nat) : Int × Int :=
  let i' := (i + 3 - a) % 3; let j' := (j + 3 - a) % 3; let k' := (k + 3 - a) % 3
  addW (turnW (sign3 i' j k) (b * i')) (addW (turnW (sign3 i j' k) (b * j' + 2 * v)) (turnW (sign3 i j k') (b * k' + v)))
/-- The entry of what is left at the first two ends, the third unmeasured, between the levels (i, j) and (i', j'). -/
def atTwo (v a b : Nat) (s t : Nat × Nat) : Int × Int :=
  sumW ((List.range 3).map fun k => mulW (wayAt v a b s.1 s.2 k) (conjW (wayAt v a b t.1 t.2 k)))
def nine : List (Nat × Nat) := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

/-- One end is uniform, whichever way the turn goes, for each of the eight turns: so no single end shows the way. -/
theorem one_end_even : (Lines.letters.all fun p => [1, 2].all fun v => nine.all fun s =>
    sumW ((List.range 3).map fun j => atTwo v p.1 p.2 (s.1, j) (s.2, j)) == (if s.1 = s.2 then (9, 0) else (0, 0))) = true := by
  decide +kernel
/-- Two ends show the way only if the turn is recorded: added up over the eight turns, which is the mean over all of them, what is left at
two ends is the same for both ways, while for the shift alone it is not. (What is left goes with W and its conjugate, once each, so the mean
over all bases is that over the eight, by Schur's lemma.) -/
theorem two_ends_alike :
    (nine.all fun s => nine.all fun t =>
      sumW (Lines.letters.map fun p => atTwo 1 p.1 p.2 s t) == sumW (Lines.letters.map fun p => atTwo 2 p.1 p.2 s t)) = true ∧
    (nine.all fun s => nine.all fun t => atTwo 1 1 0 s t == atTwo 2 1 0 s t) = false := by decide +kernel
/-- These are the two ways of `Lines.oneWay`: the step from each end to the next has the value w^v on them. -/
theorem way_step : (Lines.letters.all fun p => [1, 2].all fun v => nine.all fun s => (List.range 3).all fun k =>
    wayAt v p.1 p.2 s.2 k s.1 == mulW (turnW 1 v) (wayAt v p.1 p.2 s.1 s.2 k)) = true := by decide +kernel

end Passings
end ChainTheory
