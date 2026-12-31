import ChainTheory.Coupling
import ChainTheory.Price

/- ChainTheory.Quarks: Part K, the quarks: the texture's ingredients, spectrum, and phases.
   Checks Sec. S20 (Quarks) and Sec. S10 (Symmetries, Proposition "Strong phase"). -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part K. The quarks: the texture's ingredients, its spectrum, and its phases -/

/-!
What this part checks, on the texture of the Supplement's formula for the quarks:
(K1) The ingredients. The color configurations across a swap, 3!/(3 - k)!, are 6, 3, 1 for k = 2, 1, 0 measurements; the color
  the measurements leave open, 3 - 2k, is 3, 1, and -1, the last a count that stops at 0; on the epsilon junction of three
  qutrits each end's marginal is a third of the identity, so k measurements at distinct ends leave 3 - 2k open whatever coordinate planes
  they fix; and the up-type quarks' share, 79/172, is the number of the coupling's records that come back unchanged when the orientation of
  each measurement is reversed in place, as it is when the unit leaves, over the number of its records, both from Part A's records. The
  records of weight one also number 79, but only 34 records are both.
(K2) The balances r = M_ii M_jj / |M_ij|^2, before the price of an entry: 0 and 6 in the down-type quarks (-4/27 if the open color -1 is
  taken as a trace, not a count), 8/9 and 243/32 in the up-type quarks.
(K3) The spectrum. A tridiagonal Hermitian matrix's characteristic polynomial depends on its off-diagonal entries' moduli alone (a
  polynomial identity, checked for all Gaussian-integer entries), so that of either matrix is rational; both determinants are negative, so
  with two positive eigenvalues the lightest of either is negative and arg det(M_u M_d) = 0; each eigenvalue lies in a bracket of width
  10^-9 at whose ends the polynomial changes sign; and the brackets give m_s/m_d in (19.802, 19.804), m_b/m_s in (54.036, 54.038), m_c/m_s
  in (11.784, 11.785), and m_u/m_d in (0.4557, 0.4558), before QED and the weak clouds: 19.80, 54.04, 11.78, and 0.456.
(K4) The phases. With omega = e^(2 pi i/d), (1 + omega)^2 = omega (2 + omega + omega-bar), and 2 + omega + omega-bar is
  0, 1, 2, 3 at d = 2, 3, 4, 6: the symmetric part of two measurements that commute up to omega vanishes at a qubit and
  carries half the commutation phase, pi/d, elsewhere; and pi/6 + pi/3 = pi/2, zeta zeta^2 = zeta^3 = i.
The quark bodies' values of S_1, 85, 1125, and 4455, the carried links n = (2, 2, 3), the up-type quarks' open color (1, 1, 3) and
configurations (1, 1, 1), the Born weight 4/9 of a carried link, the 8/9 off the singlet, the factor 9/4 of the first off-diagonal entry's
square, and the 1/6 of every entry's are the Supplement's and are taken as given here. The price of an entry is the square of 2915/2912,
from the units that Part A and `Price` count, and the two orders of an up-type quark's entry count as |1 + e^(i pi/3)|^2 = 3.
What rests on standard facts: that a root lies between two points where a polynomial changes sign; that the masses
are the absolute eigenvalues. What rests on the paper: the texture formula and its ingredients (Sec. S17;
Supplement, the formula and the factors).
This part's main theorem depends on Part 0, with Part I's numbers (`QM.Cyc`, in the Algebra module), and on Part A's
definitions.
-/

namespace Quarks

/-! ## K0. Rationals -/

/-- Rationals (numerator, positive denominator), with Part 0's `qadd`, `qmul`, `qeq`. -/
def qneg (a : Int × Int) : Int × Int := (-a.1, a.2)
def qsub (a b : Int × Int) : Int × Int := qadd a (qneg b)
def qdiv (a b : Int × Int) : Int × Int := if b.1 < 0 then (-a.1 * b.2, a.2 * -b.1) else (a.1 * b.2, a.2 * b.1)
def qpow (a : Int × Int) : Nat → Int × Int
  | 0 => (1, 1)
  | n + 1 => qmul a (qpow a n)
def qint (n : Int) : Int × Int := (n, 1)
/-- The sign of a rational: 1, 0, or -1. -/
def qsign (a : Int × Int) : Int := if a.1 * a.2 > 0 then 1 else if a.1 = 0 then 0 else -1
def qlt (a b : Int × Int) : Bool := qsign (qsub b a) == 1
def qsum (xs : List (Int × Int)) : Int × Int := xs.foldl qadd (0, 1)

/-! ## K1. The ingredients -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n
/-- The color configurations across a swap with k measurements reaching the color qutrit. -/
def configs (k : Nat) : Int := (fact 3 / fact (3 - k) : Nat)
/-- The color k measurements leave open, 3 - 2k, and as a count, stopped at zero. -/
def openColor (k : Nat) : Int := 3 - 2 * k
def openCount (k : Nat) : Int := max 0 (openColor k)

/-- The epsilon junction on three qutrits: the amplitude of |i j l>. -/
def eps3 (i j l : Nat) : Int :=
  if i = j ∨ j = l ∨ i = l then 0 else if (i, j, l) = (0, 1, 2) ∨ (i, j, l) = (1, 2, 0) ∨ (i, j, l) = (2, 0, 1) then 1 else -1
def idx3 (s a : Nat) (x y : Nat) : Nat × Nat × Nat := if s = 0 then (a, x, y) else if s = 1 then (x, a, y) else (x, y, a)
def epsAt (t : Nat × Nat × Nat) : Int := eps3 t.1 t.2.1 t.2.2
/-- The marginal of end s, <a| rho_s |b>, unnormalized. -/
def marginal (s a b : Nat) : Int :=
  ((List.range 3).flatMap fun x => (List.range 3).map fun y => epsAt (idx3 s a x y) * epsAt (idx3 s b x y)).foldl (· + ·) 0
def epsNorm : Int := ((List.range 27).map fun n => eps3 (n / 9) ((n / 3) % 3) (n % 3) ^ 2).foldl (· + ·) 0
/-- The open color, times <eps|eps>/3... as 3 (<eps|eps> - sum_i <eps|P_i|eps>), P_i the plane omitting direction o_i at end i, over the
ends that are measured. -/
def openTimesNorm (measurements : List (Nat × Nat)) : Int :=
  3 * (epsNorm - (measurements.map fun r => ((List.range 3).filter (· ≠ r.2)).map (fun a => marginal r.1 a a)
    |>.foldl (· + ·) 0).foldl (· + ·) 0)
/-- Every choice of k distinct ends and of a coordinate plane at each. -/
def measurementChoices : List (List (Nat × Nat)) :=
  [[], [0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 1, 2]].flatMap fun slots =>
    slots.foldr (fun s acc => acc.flatMap fun rest => (List.range 3).map fun o => (s, o) :: rest) [[]]

/-- The two ends of the coupling's link, from Part A. -/
def recordList : List Coupling.Rec := Coupling.recs 3 2
/-- An observable carried to its dual when the orientation of its measurement is reversed: the transpose, and at a qubit the covariant dual,
epsilon O^T epsilon^-1. -/
def dualLetter (d : Nat) (m : Mat Int) : Mat Int :=
  if d = 2 then Mat.mulZ (Mat.mulZ [[0, 1], [-1, 0]] (Mat.transposeZ m)) [[0, -1], [1, 0]] else Mat.transposeZ m
/-- The sign with which the observable i at slot s comes back, 0 if it comes back as another. -/
def letterSign (s i : Nat) : Int :=
  let m := (Coupling.slotBasis 3 2 s).getD i []
  let r := dualLetter (Coupling.slotDim 3 2 s) m
  if r == m then 1 else if r == m.map (fun row => row.map (fun x => -x)) then -1 else 0
/-- The sign with which a product of observables comes back. -/
def assignSign (a : Coupling.Assign) : Int :=
  (Coupling.letterSlots a).foldl (fun p s => p * letterSign s ((Coupling.letterAt a s).getD 0)) 1
/-- A record is kept when the reversal of each measurement's orientation, in place, returns it unchanged: an outcome that is held is a
projector of eigenvalue one. -/
def kept (r : Coupling.Rec) : Bool := r.form.all (fun u => assignSign u.2 == 1)
/-- The up-type quarks' share: the records that the unit's leaving keeps, over all records. -/
def share : Int × Int := ((recordList.filter kept).length, recordList.length)
/-- The records of one way, those that no interchange returns. -/
def oneWay (r : Coupling.Rec) : Bool := Coupling.kOf 3 Coupling.objectWorld Coupling.objectTwoPoint r == 1

/-! ## K2. The texture -/

/-- S_1 of the quark bodies, in units of the strange quark's, 1125 (the Supplement's). -/
def firstPowers : List Int := [85, 1125, 4455]
def sUnit : Int := 1125
def s (i : Nat) : Int × Int := (firstPowers.getD i 0, sUnit)
/-- A carried link's Born weight, the swap's squared amplitude, and the top's string off the singlet. -/
def bornCarried : Int × Int := (4, 9)
def swapAmp2 : Int × Int := (2 * 2, 3 * 2 * 2 * 2)
/-- The price of an off-diagonal entry, g, against that of a mass: each of an entry's two values of S_1 weighs one over an entry's unit,
36^3 - 4^3, where in a mass it weighs one over the charged unit, 36^3 - 4^2. -/
def price : Int × Int :=
  let r : Int × Int := ((Coupling.chargedUnit Coupling.objectWorld Coupling.objectTwoPoint : Nat),
    (Price.entryUnit Coupling.objectWorld Coupling.objectTwoPoint : Nat))
  qmul r r
def offSinglet : Int × Int := (8, 9)

structure Sector where
  rho : Int × Int
  carried : List Nat
  t : List Int
  w : List Int
  /-- the size squared of the sum over the orders that nothing records -/
  orders : Int
  top : Int × Int

def down : Sector := ⟨(1, 1), [0, 0, 0], [openCount 2, openCount 1, openCount 0], [configs 2, configs 1, configs 0], 1, (1, 1)⟩
def up : Sector := ⟨share, [2, 2, 3], [1, 1, 3], [1, 1, 1], 3, offSinglet⟩

def Sector.c (q : Sector) (i : Nat) : Int × Int := qpow (qdiv (1, 1) bornCarried) (q.carried.getD i 0)
def Sector.diag (q : Sector) (i : Nat) : Int × Int :=
  qmul q.rho (qmul (qint (q.t.getD i 0)) (qpow (qmul (q.c i) (s i)) 2))
/-- |M_(i,i+1)|^2 before its price: rho^2 (c_i c_j s_i s_j)^2 w_i w_j / 6 (the swap's amplitude squared), times the orders' |o|^2, (3/2)^2 =
1/(4/9) on the 1-2 entry, and the top's (8/9)^2 on the 2-3 entry. -/
def Sector.bare2 (q : Sector) (i : Nat) : Int × Int :=
  qmul (qpow q.rho 2) (qmul (qpow (qmul (qmul (q.c i) (q.c (i + 1))) (qmul (s i) (s (i + 1)))) 2)
    (qmul (qmul (qint (q.w.getD i 0 * q.w.getD (i + 1) 0 * q.orders)) swapAmp2)
      (if i = 0 then qdiv (1, 1) bornCarried else qpow q.top 2)))
/-- |M_(i,i+1)|^2, with the price. -/
def Sector.off2 (q : Sector) (i : Nat) : Int × Int := qmul (q.bare2 i) (qpow price 2)
def Sector.balance (q : Sector) (i : Nat) : Int × Int := qdiv (qmul (q.diag i) (q.diag (i + 1))) (q.bare2 i)
/-- The characteristic polynomial's coefficients x^3 - tr x^2 + m2 x - det. -/
def Sector.tr (q : Sector) : Int × Int := qsum [q.diag 0, q.diag 1, q.diag 2]
def Sector.m2 (q : Sector) : Int × Int :=
  qsub (qsum [qmul (q.diag 0) (q.diag 1), qmul (q.diag 1) (q.diag 2), qmul (q.diag 0) (q.diag 2)]) (qadd (q.off2 0) (q.off2 1))
def Sector.det (q : Sector) : Int × Int :=
  qsub (qmul (q.diag 0) (qmul (q.diag 1) (q.diag 2))) (qadd (qmul (q.diag 0) (q.off2 1)) (qmul (q.diag 2) (q.off2 0)))
def Sector.p (q : Sector) (x : Int × Int) : Int × Int :=
  qsub (qadd (qpow x 3) (qmul q.m2 x)) (qadd (qmul q.tr (qpow x 2)) q.det)
/-- A sign change of the characteristic polynomial between lo and hi. -/
def Sector.brackets (q : Sector) (lo hi : Int) (den : Int) : Bool :=
  qsign (q.p (lo, den)) * qsign (q.p (hi, den)) == -1

/-! ## K3. The tridiagonal identity -/

/-- det(x - M) for M = [[d1, a, 0], [conj a, d2, b], [0, conj b, d3]], expanded along the first row, as a Gaussian
integer, with e_i = x - d_i. -/
def triDet (e1 e2 e3 : Int) (a b : GI) : GI :=
  GI.sub (GI.mul (GI.ofInt e1) (GI.sub (GI.ofInt (e2 * e3)) (GI.mul b (GI.conj b))))
    (GI.mul a (GI.mul (GI.conj a) (GI.ofInt e3)))

theorem tridiagonal (e1 e2 e3 : Int) (a b : GI) :
    triDet e1 e2 e3 a b = GI.ofInt (e1 * e2 * e3 - e1 * GI.normSq b - e3 * GI.normSq a) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [triDet, GI.sub, GI.add, GI.neg, GI.mul, GI.ofInt, GI.conj, GI.normSq, GI.mk.injEq]; constructor <;> grind

/-! ## K4. The phases -/

def omegaOf (d : Nat) : QM.Cyc := QM.Cyc.root d 1
def onePlus (d : Nat) : QM.Cyc := QM.Cyc.add QM.Cyc.one (omegaOf d)
def symPart (d : Nat) : QM.Cyc := QM.Cyc.add (QM.Cyc.ofInt 2) (QM.Cyc.add (omegaOf d) (QM.Cyc.conj (omegaOf d)))

/-! ## K5. The theorems -/

theorem ingredients :
    [configs 2, configs 1, configs 0] = [6, 3, 1] ∧ [openColor 2, openColor 1, openColor 0] = [-1, 1, 3] ∧
    [openCount 2, openCount 1, openCount 0] = [0, 1, 3] := by decide +kernel

theorem junction_marginal :
    epsNorm = 6 ∧ (List.range 3).all (fun s => (List.range 3).all fun a => (List.range 3).all fun b =>
      marginal s a b == if a = b then 2 else 0) = true ∧
    measurementChoices.all (fun r => openTimesNorm r == (3 - 2 * (r.length : Int)) * epsNorm) = true := by decide +kernel

theorem up_share : share = (79, 172) := by decide +kernel
/-- Every observable comes back as itself or as its negative, so every record is either kept or not. -/
theorem letters_return : (List.range 4).all (fun s => (List.range (Coupling.slotBasis 3 2 s).length).all fun i =>
    letterSign s i == 1 || letterSign s i == -1) = true := by decide +kernel
/-- The records of one way also number 79, and are not the same records: 34 are both. -/
theorem kept_is_not_one_way : (recordList.filter oneWay).length = 79 ∧
    (recordList.filter (fun r => kept r && oneWay r)).length = 34 := by decide +kernel

theorem balances :
    qeq (down.balance 0) (0, 1) = true ∧ qeq (down.balance 1) (6, 1) = true ∧
    qeq (up.balance 0) (8, 9) = true ∧ qeq (up.balance 1) (243, 32) = true ∧
    qeq (qdiv (qint (openColor 2 * openColor 1))
      (qmul (qmul (qint (configs 2 * configs 1)) swapAmp2) (qdiv (1, 1) bornCarried))) (-4, 27) = true := by decide +kernel

/-- The price of an off-diagonal entry, g = (2915/2912)^2, between 1.0020 and 1.0021. -/
theorem price_value : qeq price (qpow (2915, 2912) 2) = true ∧ qlt (10020, 10000) price = true ∧ qlt price (10021, 10000) = true := by
  decide +kernel

/-- The two orders of an up-type quark's entry, on the six states of a qutrit with a qubit: |1 + omega_6|^2 = 3. -/
theorem two_orders : QM.Cyc.mul (onePlus 6) (QM.Cyc.conj (onePlus 6)) = QM.Cyc.ofInt up.orders := by decide +kernel

theorem determinants_negative : qsign down.det = -1 ∧ qsign up.det = -1 := by decide +kernel

theorem down_spectrum :
    down.brackets (-44122779) (-44122778) (10 ^ 9) = true ∧ down.brackets 873760926 873760927 (10 ^ 9) = true ∧
    down.brackets 47215161852 47215161853 (10 ^ 9) = true := by decide +kernel

theorem up_spectrum :
    up.brackets (-20107188) (-20107187) (10 ^ 9) = true ∧ up.brackets 10296489926 10296489927 (10 ^ 9) = true ∧
    up.brackets 2805093341764 2805093341765 (10 ^ 9) = true := by decide +kernel

/-- The ratios of the absolute eigenvalues, from the brackets' ends, before QED and the weak clouds: m_s/m_d in (19.802, 19.804),
m_b/m_s in (54.036, 54.038), m_c/m_s in (11.784, 11.785), and m_u/m_d in (0.4557, 0.4558). -/
theorem mass_ratios :
    19802 * 44122779 < 873760926 * 1000 ∧ 873760927 * 1000 < 19804 * 44122778 ∧
    54036 * 873760927 < 47215161852 * 1000 ∧ 47215161853 * 1000 < 54038 * 873760926 ∧
    11784 * 873760927 < 10296489926 * 1000 ∧ 10296489927 * 1000 < 11785 * 873760926 ∧
    4557 * 44122779 < 20107187 * 10000 ∧ 20107188 * 10000 < 4558 * 44122778 := by decide +kernel

theorem phases :
    [2, 3, 4, 6].all (fun d => QM.Cyc.mul (onePlus d) (onePlus d) == QM.Cyc.mul (omegaOf d) (symPart d)) = true ∧
    [2, 3, 4, 6].map symPart = [QM.Cyc.ofInt 0, QM.Cyc.ofInt 1, QM.Cyc.ofInt 2, QM.Cyc.ofInt 3] ∧
    QM.Cyc.mul (QM.Cyc.zpow 1) (QM.Cyc.zpow 2) = QM.Cyc.zpow 3 ∧ QM.Cyc.zpow 3 = QM.Cyc.root 4 1 := by decide +kernel

theorem main :
    share = (79, 172) ∧
    (qeq (down.balance 1) (6, 1) = true ∧ qeq (up.balance 0) (8, 9) = true ∧ qeq (up.balance 1) (243, 32) = true) ∧
    (qsign down.det = -1 ∧ qsign up.det = -1) ∧
    (down.brackets 873760926 873760927 (10 ^ 9) = true ∧ up.brackets 10296489926 10296489927 (10 ^ 9) = true) :=
  ⟨up_share, ⟨balances.2.1, balances.2.2.1, balances.2.2.2.1⟩, determinants_negative,
    ⟨down_spectrum.2.1, up_spectrum.2.1⟩⟩

end Quarks

end ChainTheory
