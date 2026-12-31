import ChainTheory.Qubits
import ChainTheory.Questions

/- ChainTheory.Frames: Part S, what changes of basis (`frame` in the names here) keep at a corner, what found pairs leave, full links.
   Checks Sec. S41 (Inputs), Sec. S2 (States), Sec. S32 (Beginning), and Sec. S1 (Postulate). -/

set_option autoImplicit false

namespace ChainTheory
namespace Frames

open Lean.Grind
open Lines (M3 s3 tr mul add sc one on3 closed_lines)

/-! ## Real rotations at a corner (Lemma "All or none" (i), its second half) -/

section
variable {K : Type} [CommRing K]
/-- At a corner of a core ring, a qutrit, the changes of basis are the real rotations, and a rule keeps the numbers, the operators that
change sign under a transpose by one number s, and the other operators without a trace by another, q (their parts of three and of five do
not mix: the rotations' representations, from the books). Here `three` and `five` are these two parts of an operator. -/
def three (A : M3 K) : M3 K := fun i j => A i j - A j i
def five (A : M3 K) : M3 K := fun i j => 3 * (A i j + A j i) - 2 * tr A * (one : M3 K) i j

/-- Two of the three, and their product: it has a part among the five. So a rule that keeps the three and products keeps the
five. -/
theorem three_make_five : ∃ A B : M3 Int, (∀ i j, A i j = - A j i) ∧ (∀ i j, B i j = - B j i) ∧ five (mul A B) 0 1 = 3 := by
  refine ⟨fun i j => if (i, j) = (2, 1) then 1 else if (i, j) = (1, 2) then -1 else 0,
    fun i j => if (i, j) = (0, 2) then 1 else if (i, j) = (2, 0) then -1 else 0, by decide, by decide, by decide⟩
/-- And the other way round. -/
theorem five_make_three : ∃ A B : M3 Int, (∀ i j, A i j = A j i) ∧ tr A = 0 ∧ (∀ i j, B i j = B j i) ∧ tr B = 0
    ∧ three (mul A B) 0 1 = 2 := by
  refine ⟨fun i j => if (i, j) = (0, 1) ∨ (i, j) = (1, 0) then 1 else 0,
    fun i j => if (i, j) = (0, 0) then -1 else if (i, j) = (1, 1) then 1 else 0, by decide, by decide, by decide, by decide, by decide⟩
/-- So here the clause `it keeps products` is needed, and the two choices left are all or none. -/
theorem corner_all_or_none (s q : Bool) (h1 : s = true → q = true) (h2 : q = true → s = true) : s = q := by
  cases s <;> cases q <;> simp_all

/-- This is so at a QUTRIT, as the lemma has it. At a QUBIT, the operators x + y e, with e = [[0, 1], [-1, 0]], are kept by every real
rotation [[c, d], [-d, c]] and by products, and they are neither all operators nor the numbers alone. -/
theorem third_choice_at_a_qubit (c d x y x' y' : K) (h : c * c + d * d = 1) :
    -- the rotation of e = (0, 1; -1, 0), entry by entry, is e
    (c * (0 * c + 1 * d) + d * (-1 * c + 0 * d) = 0 ∧ c * (0 * -d + 1 * c) + d * (-1 * -d + 0 * c) = 1
      ∧ -d * (0 * c + 1 * d) + c * (-1 * c + 0 * d) = -1 ∧ -d * (0 * -d + 1 * c) + c * (-1 * -d + 0 * c) = 0)
    -- (x + y e)(x' + y' e) = (x x' - y y') + (x y' + y x') e
    ∧ (x * x' + y * -y' = x * x' - y * y' ∧ x * y' + y * x' = x * y' + y * x'
      ∧ -y * x' + x * -y' = -(x * y' + y * x') ∧ -y * y' + x * x' = x * x' - y * y') := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> grind
end

/-- And at a QUQUART: the unit quaternions' three operators keep their span under the six generators of the real rotations of four levels,
and with the numbers they close under products. So `at the corners` (qutrits) cannot be left out. -/
def quat : List (Mat Int) :=
  [[[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]], [[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]],
   [[0, 0, 0, -1], [0, 0, -1, 0], [0, 1, 0, 0], [1, 0, 0, 0]]]
def rot4 (a b : Nat) : Mat Int := Mat.tabulate 4 4 fun i j => if (i, j) = (a, b) then 1 else if (i, j) = (b, a) then -1 else 0
def span3 (n : Int) (c : Int × Int × Int) : Mat Int := Mat.tabulate 4 4 fun i j =>
  n * (if i = j then 1 else 0) + c.1 * Mat.get 0 (quat.getD 0 []) i j + c.2.1 * Mat.get 0 (quat.getD 1 []) i j
    + c.2.2 * Mat.get 0 (quat.getD 2 []) i j
def coefs : List (Int × Int × Int) := [-1, 0, 1].flatMap fun a => [-1, 0, 1].flatMap fun b => [-1, 0, 1].map fun c => (a, b, c)
theorem third_choice_at_a_ququart :
    ((List.range 4).all fun a => (List.range a).all fun b => quat.all fun q =>
      coefs.any fun c => Mat.subZ (Mat.mulZ (rot4 a b) q) (Mat.mulZ q (rot4 a b)) == span3 0 c) = true
    ∧ (quat.all fun p => quat.all fun q => [-1, 0].any fun n => coefs.any fun c => Mat.mulZ p q == span3 n c) = true := by
  decide +kernel

/-! ## What the found pairs leave of a site; full links line up a qutrit (Lemmas "What the found pairs leave of a site" and "Full links line
up a qutrit") -/

section
variable {K : Type} [CommRing K]
/-- Lemma "What the found pairs leave of a site" (ii): the singlets of the three choices, each beside the same state v of the qubit that is
left, add up to none with suitable signs, so what is impossible for two of them is impossible for the third. -/
theorem three_singlets (v : Fin 2 → K) : ∀ i j k : Fin 2,
    let e : Fin 2 → Fin 2 → K := fun a b => if a = b then 0 else if a = 0 then 1 else -1
    e i j * v k + e j k * v i + e k i * v j = 0 := by
  intro i j k
  have two : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases two i with h | h <;> rcases two j with h' | h' <;> rcases two k with h'' | h'' <;> subst h <;> subst h' <;> subst h'' <;>
    simp <;> grind
end

/-- The exchange of the qubits p and q among three, on the 8 words. -/
def exch (p q : Nat) : Mat Int := Mat.tabulate 8 8 fun i j =>
  let b := fun (n k : Nat) => n / 2 ^ k % 2
  if (List.range 3).all fun k => b i k == b j (if k = p then q else if k = q then p else k) then 1 else 0
/-- Twice the singlet's projector on the qubits p and q. -/
def sing (p q : Nat) : Mat Int := Mat.subZ (Mat.tabulate 8 8 fun i j => if i = j then 1 else 0) (exch p q)

/-- Lemma "What the found pairs leave of a site" (ii), the bits: if p and q are joined, their far ends are the singlet for certain (Tr S S =
2 Tr S for twice the projector), and any other two are found joined with the chance 1/4 (Tr S S' = (1/4) of that). With the three choices
alike, the far ends are uniform on Tr = 4 states (two bits), where one choice has 2 (one bit). -/
theorem found_site_bits :
    let S := sing 0 1; let S' := sing 1 2; let S'' := sing 0 2
    let T := Mat.subZ S (Mat.scaleZ (-1) (Mat.subZ S' (Mat.scaleZ (-1) S'')))
    Mat.mulZ S S = Mat.scaleZ 2 S ∧ Mat.traceZ S = 2 * 2 ∧ Mat.traceZ (Mat.mulZ S S) = 4 * Mat.traceZ (Mat.mulZ S S')
      ∧ Mat.traceZ (Mat.mulZ S S') = Mat.traceZ (Mat.mulZ S S'') ∧ Mat.mulZ T T = Mat.scaleZ 3 T ∧ Mat.traceZ T = 3 * 4 := by
  decide +kernel

section
variable {K : Type} [CommRing K]
/-- The operator 1 - c c* that leaves out the direction c (`cb` its bra). -/
def leaveOut (c cb : Fin 3 → K) : M3 K := fun i j => (if i = j then 1 else 0) - c i * cb j
def dotp (a b : Fin 3 → K) : K := s3 fun i => a i * b i

/-- Lemma "Full links line up a qutrit", the trace: three links that leave out the unit directions a, b, c pass 2 - 2 r of epsilon's 6, with
r the real part of <a|b><b|c><c|a> (here t + t' = 2 r, t' the way back). -/
theorem passed (a ab b bb c cb : Fin 3 → K) (ha : dotp ab a = 1) (hb : dotp bb b = 1) (hc : dotp cb c = 1) :
    on3 (leaveOut a ab) (leaveOut b bb) (leaveOut c cb)
      = 2 - (dotp ab b * dotp bb c * dotp cb a + dotp ab c * dotp cb b * dotp bb a) := by
  rw [closed_lines]
  have h1 : ∀ x xb : Fin 3 → K, dotp xb x = 1 → tr (leaveOut x xb) = 2 := by
    intro x xb h; simp [tr, s3, leaveOut, dotp] at *; grind
  have h2 : ∀ x xb y yb : Fin 3 → K, dotp xb x = 1 → dotp yb y = 1 →
      tr (mul (leaveOut x xb) (leaveOut y yb)) = 1 + dotp xb y * dotp yb x := by
    intro x xb y yb h h'; simp [tr, mul, s3, leaveOut, dotp] at *; grind
  have h3 : ∀ x xb y yb z zb : Fin 3 → K, dotp xb x = 1 → dotp yb y = 1 → dotp zb z = 1 →
      tr (mul (leaveOut x xb) (mul (leaveOut y yb) (leaveOut z zb)))
        = dotp xb y * dotp yb x + dotp yb z * dotp zb y + dotp xb z * dotp zb x - dotp xb y * dotp yb z * dotp zb x := by
    intro x xb y yb z zb h h' h''; simp [tr, mul, s3, leaveOut, dotp] at *; grind
  rw [h1 a ab ha, h1 b bb hb, h1 c cb hc, h2 b bb c cb hb hc, h2 a ab c cb ha hc, h2 a ab b bb ha hb,
    h3 a ab b bb c cb ha hb hc, h3 a ab c cb b bb ha hc hb]
  grind
end

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem square_nonneg (a : K) : 0 ≤ a * a := by
  rcases Std.le_total (a := (0 : K)) (b := a) with h | h
  · exact OrderedRing.mul_nonneg h h
  · have h' : 0 ≤ -a := by grind
    have := OrderedRing.mul_nonneg h' h'
    grind

/-- Lemma "Full links line up a qutrit", the algebra: let the three links be uniform, which asks for r^2 = -x (1 - y - z) and its two like
(the states' trace and determinant), with the overlaps between 0 and 1 and the determinant of the three directions' overlaps not negative.
Then the three directions are at right angles, or all three are one, where `passed` is 2 - 2 r = 0 and nothing passes. -/
theorem lined_up (x y z r : K) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h1 : r * r = -(x * (1 - y - z))) (h2 : r * r = -(y * (1 - z - x))) (h3 : r * r = -(z * (1 - x - y)))
    (hd : 0 ≤ 1 - x - y - z + 2 * r) : (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 1 ∧ y = 1 ∧ z = 1 ∧ r = 1) := by
  have dom : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0 := by intro a b h; grind
  have all_one : ∀ y r : K, r * r = y → 0 ≤ 2 * r - 1 - y → r = 1 := by
    intro y r h h'
    have := square_nonneg (r - 1)
    have e : (r - 1) * (r - 1) = 0 := by grind
    rcases dom _ _ e with h | h <;> grind
  have hxy : (x - y) * (1 - z) = 0 := by grind
  have hyz : (y - z) * (1 - x) = 0 := by grind
  have hzx : (z - x) * (1 - y) = 0 := by grind
  have alike : x = y → y = z → (x = 0 ∧ y = 0 ∧ z = 0) ∨ (x = 1 ∧ y = 1 ∧ z = 1 ∧ r = 1) := by
    intro e1 e2; subst e1; subst e2
    have h4 : r * r = x * (2 * x - 1) := by grind
    by_cases hx0 : x = 0
    · left; exact ⟨hx0, hx0, hx0⟩
    · right
      have hpos : 0 < x := by grind
      have hhalf : 1 ≤ 2 * x := by
        apply Classical.byContradiction; intro hn
        have hq : 0 < 1 - 2 * x := by grind
        have := OrderedRing.mul_pos hpos hq
        have := square_nonneg r
        grind
      -- 2 r is at least 3 x - 1, which is above zero, so 4 r^2 is at least (3 x - 1)^2
      have h5 : 0 ≤ 2 * r - (3 * x - 1) := by grind
      have h6 : 0 ≤ 2 * r + (3 * x - 1) := by grind
      have h7 := OrderedRing.mul_nonneg h5 h6
      have h8 := square_nonneg (1 - x)
      have h9 : (1 - x) * (1 - x) = 0 := by grind
      have hx1 : x = 1 := by rcases dom _ _ h9 with h | h <;> grind
      refine ⟨hx1, hx1, hx1, all_one x r (by rw [h4, hx1]; grind) (by grind)⟩
  rcases dom _ _ hxy with ea | ea
  · rcases dom _ _ hyz with eb | eb
    · exact alike (by grind) (by grind)
    · -- x = 1 and x = y: r^2 = z
      right
      have hx1 : x = 1 := by grind
      have hy1 : y = 1 := by grind
      have hz' : r * r = z := by rw [hx1, hy1] at h1; grind
      have hr := all_one z r hz' (by grind)
      exact ⟨hx1, hy1, by rw [← hz', hr]; grind, hr⟩
  · -- z = 1
    have hz1 : z = 1 := by grind
    right
    rcases dom _ _ hyz with eb | eb
    · have hy1 : y = 1 := by grind
      have hx' : r * r = x := by rw [hy1, hz1] at h1; grind
      have hr := all_one x r hx' (by grind)
      exact ⟨by rw [← hx', hr]; grind, hy1, hz1, hr⟩
    · have hx1 : x = 1 := by grind
      have hy' : r * r = y := by rw [hx1, hz1] at h2; grind
      have hr := all_one y r hy' (by grind)
      exact ⟨hx1, by rw [← hy', hr]; grind, hz1, hr⟩
end

/-! ## Closed lines at one site (Lemma "Closed lines" (iii)); passages -/

/-- All orders of k ends, as lists. -/
def orders : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (orders k).flatMap fun p => (List.range (k + 1)).map fun i => p.take i ++ [k] ++ p.drop i
/-- The lines that an exchange closes: its cycles, counted by their least member. -/
def lines (p : List Nat) : Nat :=
  ((List.range p.length).filter fun i =>
    let orbit := (List.range p.length).foldl (fun (acc : List Nat) _ => acc ++ [p.getD (acc.getLastD i) 0]) [i]
    orbit.all fun x => decide (i ≤ x)).length

/-- Lemma "Closed lines" (iii): for k ends at one full site, the signed sum of d^lines over the exchanges is d (d-1) ... (d-k+1),
for up to five ends at every d (both sides are polynomials of degree k, checked at the k + 2 values d = 0 .. k + 1); the sign
is (-1)^(k - lines). -/
theorem falling :
    ([1, 2, 3, 4, 5].all fun k => (List.range (k + 2)).all fun d =>
      ((orders k).map fun p => (-1 : Int) ^ (k - lines p) * (d : Int) ^ lines p).foldl (· + ·) 0
        == ((List.range k).map fun (i : Nat) => (d : Int) - (i : Int)).foldl (· * ·) 1) = true := by decide +kernel

/-- Lemma "What a hub lets through" (i), (ii), and Lemma "Where two measurements of light meet", the ranks: past a corner into a (2, 3) link
go 3 + 2 - 3 = 2 directions, a pair; past a hub into its (2, 3) link 3 + 2 - 4 = 1, and between two measured links at a qutrit 2 + 2 - 3 =
1, no pair; and the unmeasured link's connected part is (3^2 - 1)(2^2 - 1) = 24. -/
theorem passages : 3 + 2 - 3 = 2 ∧ 3 + 2 - 4 = 1 ∧ 2 + 2 - 3 = 1 ∧ (3 ^ 2 - 1) * (2 ^ 2 - 1) = 24 := by decide

/-- Lemma "What two swaps share" (iii) and Lemma "Held outcomes", `the identity less a projector of rank one is no product`: a product X (x)
Y of projectors of ranks a and b, up to d, would have the rank a b = d^2 - 1, which no such ranks meet for d from 2 on. -/
theorem no_mixed_answer (d a b : Nat) (hd : 2 ≤ d) (ha : a ≤ d) (hb : b ≤ d) : a * b + 1 ≠ d * d := by
  intro h
  rcases Nat.lt_or_ge a d with h1 | h1
  · have h2 : a * b ≤ (d - 1) * d := Nat.mul_le_mul (by omega) hb
    have h3 : (d - 1) * d = d * d - d := by rw [Nat.sub_mul, Nat.one_mul]
    have h4 : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
    omega
  · have ea : a = d := by omega
    subst ea
    rcases Nat.lt_or_ge b a with h2 | h2
    · have h3 : a * b ≤ a * (a - 1) := Nat.mul_le_mul_left a (by omega)
      have h4 : a * (a - 1) = a * a - a := by rw [Nat.mul_sub, Nat.mul_one]
      have h5 : 2 * a ≤ a * a := Nat.mul_le_mul_right a hd
      omega
    · have : b = a := by omega
      subst this; omega

end Frames
end ChainTheory
