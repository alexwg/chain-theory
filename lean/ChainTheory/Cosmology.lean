import ChainTheory.Coupling
import ChainTheory.Leptons
import ChainTheory.Values

/- ChainTheory.Cosmology: Part Q, cosmology: the integers that uninterrupted measurements take, and two values.
   Checks Secs. S30 (Horizons), S33 (Inflation), S34 (Dark matter), S35 (Baryogenesis), and S39 (Dark energy). -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part Q. Cosmology: the integers that uninterrupted measurements take, and two values -/

/-!
What this part checks:
(Q1) The relic's handedness. On the relic's four qubits the state chi = t(01|23) + omega t(12|03) + omega^2 t(20|13), t two
  singlets, is a singlet of the four, and every one of the 24 placements of the four qubits takes it to a cube root of
  unity times itself or to minus one times its conjugate, its other handedness. Those that keep the handedness are the 12 even
  placements, and they close under composition (the group A_4); four carry each cube root of unity, so their CP-odd
  parts sum to zero over the twelve.
(Q2) The matter excess's count. A 3-cycle of three qubits multiplies chi by omega or its conjugate, whose CP-odd part is
  sqrt 3/2, and 12 Im omega = 6 sqrt 3, whose square is 108.
(Q3) The relic's price. The space of a coupling's measured ends has S = 24 * 36^2 = 31104 dimensions (Part A's), a measured arm has 36 ways,
  and two measurements have 36^2 = 1296 ordered pairs of ways, so m_X/M_a = 1296/31104^2 = 1/864^2, every body's price; and with the relic
  measured without interruption on its own sphere, 36^2 m_end = 4 pi (M_a/m_X)^2, so m_end = 4 pi 12^8.
(Q4) The tick's tilt. The tick's ends are qubits, d = 2; its amplitudes up to phase are a size and SU(d), d^2 = 4
  dimensions; a power p of the radius is harmonic in n dimensions exactly for p = 0 and p = 2 - n, so the correction
  falls as the inverse square, and the tilt's coefficient 2 (n - 1)/n is 3/2.
(Q5) The final horizon's count. The electron's S_1 is 67 from either dock (Part B's), so the horizon counts
  67^2 = 4489 ordered pairs, times e^(2/alpha(0)).
(Q6) Two values. G Lambda = 3 pi/(67^2 ln 2 e^(2/alpha(0))) lies between 2.840 138 and 2.840 139 times 10^-122, and log_2 of
  the horizon's count between 407.534 and 407.535, with alpha(0) Part F's; and with G = a/(4 ln 2) and M_a = a^(-1/2) the
  relic's mass is (1296/31104^2) M_P/(2 sqrt(ln 2)), between 9.822 and 9.823 times 10^12 GeV at the measured Planck
  mass, 1.220 890 * 10^19 GeV.
What rests on the paper: which measurement each number belongs to (the uninterrupted measurement and the statements on cosmology, Table
"Every step"), that each of the 12 closings leaves one unit weighed by Im omega, that by the end each placement has had one closing, in
every volume, slow roll and the mode equation, and the thermal history: this part checks integers, exact identities, and two closed forms,
and no solution of a differential equation. In Q6 the functions are entered as their series: the exponential's and ln 2 = sum 1/(k 2^k) with
their remainders, and pi by Machin's formula, whose partial sums alternate about it; that these series bound the functions is ordinary
analysis and is not formalized here.
This part's main theorem depends on Part 0 and on the definitions of Parts A, B, and F, whose counts it evaluates.
-/

namespace Cosmology

open QM (Cyc)

/-! ## Q1. The relic's handedness -/

/-- The value of qubit k (0 to 3) in the basis state i of four qubits. -/
def bit (i k : Nat) : Nat := i / 2 ^ (3 - k) % 2
/-- The singlet of two qubits. -/
def eps (a b : Nat) : Int := if a = 0 ∧ b = 1 then 1 else if a = 1 ∧ b = 0 then -1 else 0
/-- A state of the four qubits, its sixteen amplitudes. -/
abbrev State := List Cyc
def tabulate (f : Nat → Cyc) : State := (List.range (2 ^ 4)).map f
/-- Two singlets, on qubits (a, b) and on (c, d). -/
def ties (a b c d : Nat) : State :=
  tabulate fun i => Cyc.ofInt (eps (bit i a) (bit i b) * eps (bit i c) (bit i d))
def scale (z : Cyc) (s : State) : State := s.map (Cyc.mul z)
def add (s t : State) : State := List.zipWith Cyc.add s t
def conj (s : State) : State := s.map Cyc.conj
/-- omega, a primitive cube root of unity. -/
def omega (k : Nat) : Cyc := Cyc.root 3 k
/-- The relic's four-qubit singlet of one handedness. -/
def chi : State := add (ties 0 1 2 3) (add (scale (omega 1) (ties 1 2 0 3)) (scale (omega 2) (ties 2 0 1 3)))
/-- A placement moves the qubits: qubit k of the new state is qubit (sigma k) of the old one. -/
def place (sigma : List Nat) (s : State) : State :=
  tabulate fun i => s.getD ((List.range 4).foldl (fun acc k => acc + bit i k * 2 ^ (3 - sigma.getD k 0)) 0) Cyc.zero
/-- The 24 placements. -/
def placements : List (List Nat) := Coupling.perms [0, 1, 2, 3]
/-- The number of inversions of a placement. -/
def inversions (l : List Nat) : Nat :=
  ((List.range l.length).flatMap fun i =>
    (List.range l.length).filter fun j => decide (i < j) && decide (l.getD j 0 < l.getD i 0)).length
/-- The placement takes chi to omega^k chi. -/
def keepsBy (k : Nat) (sigma : List Nat) : Bool := decide (place sigma chi = scale (omega k) chi)
/-- The placement keeps the handedness: it takes chi to a cube root of unity times itself. -/
def keepsHandedness (sigma : List Nat) : Bool := [0, 1, 2].any fun k => keepsBy k sigma
/-- The placement exchanges the handednesses: it takes chi to minus a cube root of unity times its conjugate. -/
def exchangesHandedness (sigma : List Nat) : Bool :=
  [0, 1, 2].any fun k => decide (place sigma chi = scale (Cyc.mul (Cyc.ofInt (-1)) (omega k)) (conj chi))
/-- The placements that keep the handedness. -/
def handedness : List (List Nat) := placements.filter keepsHandedness
/-- One placement after another. -/
def compose (sigma tau : List Nat) : List Nat := (List.range 4).map fun k => sigma.getD (tau.getD k 0) 0
/-- The total spin's lowering operator on the four qubits, and its third component doubled. -/
def lower (s : State) : State :=
  tabulate fun i => Cyc.sum ((List.range 4).map fun k => if bit i k = 1 then s.getD (i - 2 ^ (3 - k)) Cyc.zero else Cyc.zero)
def twoSz (s : State) : State :=
  tabulate fun i => Cyc.mul (Cyc.ofInt ((List.range 4).foldl (fun acc k => acc + (1 - 2 * (bit i k : Int))) 0))
    (s.getD i Cyc.zero)
def zeroState : State := tabulate fun _ => Cyc.zero

/-- chi is a singlet of the four qubits, not zero, and orthogonal to its conjugate, its other handedness. -/
theorem chi_singlet :
    lower chi = zeroState ∧ twoSz chi = zeroState ∧ chi ≠ zeroState ∧ QM.inner chi (conj chi) = Cyc.zero := by
  decide +kernel

/-- Of the 24 placements the even ones, 12, keep the handedness, and the odd ones, 12, exchange the handednesses. -/
theorem handednesses :
    placements.length = 24 ∧ handedness.length = 12 ∧
    placements.all (fun s => (keepsHandedness s == decide (inversions s % 2 = 0)) &&
      (exchangesHandedness s == decide (inversions s % 2 = 1))) = true := by decide +kernel

/-- The placements that keep the handedness close under composition. -/
theorem handedness_closed :
    handedness.all (fun s => handedness.all fun t => handedness.contains (compose s t)) = true := by decide +kernel

/-- Four of the 12 carry each cube root of unity, so over the 12 the CP-odd parts sum to zero. -/
theorem handedness_phases :
    [0, 1, 2].map (fun k => (handedness.filter (keepsBy k)).length) = [4, 4, 4] ∧
    Cyc.add (omega 0) (Cyc.add (omega 1) (omega 2)) = Cyc.zero := by decide +kernel

/-! ## Q2. The matter excess's count -/

/-- Twice i times the imaginary part. -/
def twoIIm (z : Cyc) : Cyc := Cyc.add z (Cyc.mul (Cyc.ofInt (-1)) (Cyc.conj z))
/-- i, and sqrt 3 = zeta + zeta^-1. -/
def cI : Cyc := Cyc.root 4 1
def sqrt3 : Cyc := Cyc.add (Cyc.zpow 1) (Cyc.conj (Cyc.zpow 1))
/-- The count n = |handedness| Im omega, as twice i times itself. -/
def excess : Cyc := Cyc.mul (Cyc.ofInt handedness.length) (twoIIm (omega 1))

/-- A 3-cycle takes chi to omega chi and its inverse to omega^2 chi, the two conjugate; i^2 = -1, sqrt 3 squared is 3,
and 2 i Im omega = i sqrt 3. -/
theorem three_cycle :
    keepsBy 1 [1, 2, 0, 3] = true ∧ keepsBy 2 [2, 0, 1, 3] = true ∧ Cyc.conj (omega 1) = omega 2 ∧
    Cyc.mul cI cI = Cyc.ofInt (-1) ∧ Cyc.mul sqrt3 sqrt3 = Cyc.ofInt 3 ∧
    twoIIm (omega 1) = Cyc.mul cI sqrt3 := by decide +kernel

/-- n = 12 Im omega = 6 sqrt 3: 2 i n = 2 i (6 sqrt 3), and (2 i n)^2 = -4 * 108, so n^2 = 108. -/
theorem excess_count :
    excess = Cyc.mul (Cyc.mul (Cyc.ofInt 2) cI) (Cyc.mul (Cyc.ofInt 6) sqrt3) ∧
    Cyc.mul excess excess = Cyc.ofInt (-(4 * 108)) := by decide +kernel

/-! ## Q3. The relic's price -/

/-- S, the dimension of the space of the coupling's measured ends, and a measured arm's ways (Part A). -/
def register : Nat := Coupling.readoutDim Coupling.objectWorld Coupling.objectTwoPoint
def arm : Nat := Coupling.armDim true 3 2
/-- Ordered pairs of ways, one for each measurement. -/
def pairsOf (w : Nat) : List (Nat × Nat) :=
  (List.range w).flatMap fun i => (List.range w).map fun j => (i, j)

theorem relic_price :
    register = 24 * 36 ^ 2 ∧ register = 31104 ∧ arm = 36 ∧ (pairsOf arm).length = 36 ^ 2 ∧
    (pairsOf arm).length * 864 ^ 2 = register ^ 2 ∧ (864 ^ 2) ^ 2 = (pairsOf arm).length * 12 ^ 8 := by decide +kernel

/-! ## Q4. The tick's tilt -/

/-- The dimension of the tick's amplitudes up to phase: a size, and the traceless generators of its ends. -/
def amplitudes (d : Nat) : Nat := 1 + (d * d - 1)
/-- The radial Laplacian in n dimensions on the power p of the radius, as the coefficient of the power p - 2. -/
def radial (n p : Int) : Int := p * (p - 1) + (n - 1) * p
/-- The tilt's coefficient, numerator and denominator: for a plateau whose correction falls as the power k = n - 2,
1 - n_s = [2 (k + 1)/(k + 2)]/N. -/
def tilt (n : Nat) : Nat × Nat := (2 * (n - 2 + 1), n - 2 + 2)

/-- In any dimension the harmonic powers of the radius are p = 0 and p = 2 - n. -/
theorem tick_tilt_harmonic (n p : Int) : radial n p = 0 ↔ p = 0 ∨ p = 2 - n := by
  have h : radial n p = p * (p + n - 2) := by
    unfold radial
    rw [Int.mul_comm (n - 1) p, ← Int.mul_add]
    congr 1
    omega
  rw [h, Int.mul_eq_zero]
  omega

/-- The tick's four dimensions, its inverse square, and its 3/2. -/
theorem tick_tilt :
    amplitudes 2 = 4 ∧ (∀ p : Int, radial (amplitudes 2 : Nat) p = 0 ↔ p = 0 ∨ p = -2) ∧
    2 * (tilt (amplitudes 2)).1 = 3 * (tilt (amplitudes 2)).2 := by
  refine ⟨by decide, fun p => ?_, by decide⟩
  have h := tick_tilt_harmonic (amplitudes 2 : Nat) p
  have e : ((amplitudes 2 : Nat) : Int) = 4 := by decide
  rw [e] at h ⊢
  rw [h]
  omega

/-! ## Q5. The final horizon's count -/

/-- The electron's S_1 from one dock times that from the other. -/
def horizonPairs : Nat := Leptons.networkE.firstPower 7 * Leptons.networkE.firstPower 8

theorem horizon_pairs : horizonPairs = 67 ^ 2 ∧ horizonPairs = 4489 := by decide +kernel

/-! ## Q6. Two values -/

/-- The scale of the series' sums. -/
def unit : Nat := 10 ^ 40
/-- The exponential's series at n/d to K terms, each rounded down: (sum, next term). -/
def expDown (n d K : Nat) : Nat × Nat :=
  (List.range K).foldl (fun s k => (s.1 + s.2, s.2 * n / (d * (k + 1)))) (0, unit)
/-- The same, each rounded up. -/
def expUp (n d K : Nat) : Nat × Nat :=
  (List.range K).foldl (fun s k => (s.1 + s.2, s.2 * n / (d * (k + 1)) + 1)) (0, unit)
/-- Below e^(n/d), and above it where 2 n is at most d K, so that each later term is at most half the one before. -/
def expLo (n d K : Nat) : Nat := (expDown n d K).1
def expHi (n d K : Nat) : Nat := (expUp n d K).1 + 2 * (expUp n d K).2
/-- ln 2 = sum over k from 1 of 1/(k 2^k), to K terms, below and above. -/
def lnTwoLo (K : Nat) : Nat := (List.range K).foldl (fun s k => s + unit / ((k + 1) * 2 ^ (k + 1))) 0
def lnTwoHi (K : Nat) : Nat := (List.range K).foldl (fun s k => s + unit / ((k + 1) * 2 ^ (k + 1)) + 1) 0 + unit / 2 ^ K + 1
/-- arctan(1/m), to 2 K terms of its alternating series, below; and to 2 K + 1, above. -/
def arctanLo (m K : Nat) : Nat :=
  (List.range K).foldl (fun s j =>
    s + unit / ((4 * j + 1) * m ^ (4 * j + 1)) - (unit / ((4 * j + 3) * m ^ (4 * j + 3)) + 1)) 0
def arctanHi (m K : Nat) : Nat :=
  (List.range K).foldl (fun s j =>
    s + (unit / ((4 * j + 1) * m ^ (4 * j + 1)) + 1) - unit / ((4 * j + 3) * m ^ (4 * j + 3))) 0 +
    unit / ((4 * K + 1) * m ^ (4 * K + 1)) + 1
/-- pi = 16 arctan(1/5) - 4 arctan(1/239). -/
def piLo : Nat := 16 * arctanLo 5 20 - 4 * arctanHi 239 20
def piHi : Nat := 16 * arctanHi 5 20 - 4 * arctanLo 239 20

/-- 2/alpha(0), below and above, over 10^30: Part F's bracket of the coupling's readout. -/
def grid : Nat := 10 ^ 30
def exponentLo : Nat := (2 * Values.alphaInvNum * (grid : Int) / (Values.bracket Values.numer).2).toNat
def exponentHi : Nat := (2 * Values.alphaInvNum * (grid : Int) / (Values.bracket Values.numer).1).toNat + 1
def terms : Nat := 900
/-- The final horizon's count, 67^2 e^(2/alpha(0)), times `unit`. -/
def countLo : Nat := horizonPairs * expLo exponentLo grid terms
def countHi : Nat := horizonPairs * expHi exponentHi grid terms

/-- The sums' own checks: pi and ln 2 to thirty digits, the exponent, and the later terms' halving. -/
theorem series_brackets :
    3141592653589793238462643383279 * 10 ^ 10 < piLo ∧ piHi < 3141592653589793238462643383280 * 10 ^ 10 ∧
    693147180559945309417232121458 * 10 ^ 10 < lnTwoLo 150 ∧ lnTwoHi 150 < 693147180559945309417232121459 * 10 ^ 10 ∧
    274071998379131 * 10 ^ 18 < exponentLo ∧ exponentHi < 274071998379133 * 10 ^ 18 ∧
    2 * exponentHi ≤ grid * terms ∧ piLo < piHi ∧ lnTwoLo 150 < lnTwoHi 150 := by decide +kernel

/-- G Lambda = 3 pi/(67^2 ln 2 e^(2/alpha(0))) lies in (2.840 138, 2.840 139) * 10^-122. -/
theorem lambda_value :
    2840138 * (countHi * lnTwoHi 150) < 3 * piLo * unit * 10 ^ 128 ∧
    3 * piHi * unit * 10 ^ 128 < 2840139 * (countLo * lnTwoLo 150) := by decide +kernel

/-- log_2 of the final horizon's count lies in (407.534, 407.535): its 1000th power against powers of two. -/
theorem horizon_bits :
    2 ^ 407534 * unit ^ 1000 < countLo ^ 1000 ∧ countHi ^ 1000 < 2 ^ 407535 * unit ^ 1000 := by decide +kernel

/-- The relic's mass, (1296/S^2) M_a with M_a^2 = M_P^2/(4 ln 2), at M_P = 1.220 890 * 10^19 GeV: between 9.822 and
9.823 times 10^12 GeV, squared. -/
theorem relic_mass :
    let p := (pairsOf arm).length
    9822 ^ 2 * 10 ^ 18 * (4 * lnTwoHi 150) * register ^ 4 < p ^ 2 * (1220890 * 10 ^ 13) ^ 2 * unit ∧
    p ^ 2 * (1220890 * 10 ^ 13) ^ 2 * unit < 9823 ^ 2 * 10 ^ 18 * (4 * lnTwoLo 150) * register ^ 4 := by decide +kernel

theorem main :
    (placements.length = 24 ∧ handedness.length = 12 ∧
      placements.all (fun s => (keepsHandedness s == decide (inversions s % 2 = 0)) &&
        (exchangesHandedness s == decide (inversions s % 2 = 1))) = true) ∧
    (excess = Cyc.mul (Cyc.mul (Cyc.ofInt 2) cI) (Cyc.mul (Cyc.ofInt 6) sqrt3) ∧
      Cyc.mul excess excess = Cyc.ofInt (-(4 * 108))) ∧
    (register = 24 * 36 ^ 2 ∧ register = 31104 ∧ arm = 36 ∧ (pairsOf arm).length = 36 ^ 2 ∧
      (pairsOf arm).length * 864 ^ 2 = register ^ 2 ∧ (864 ^ 2) ^ 2 = (pairsOf arm).length * 12 ^ 8) ∧
    (amplitudes 2 = 4 ∧ (∀ p : Int, radial (amplitudes 2 : Nat) p = 0 ↔ p = 0 ∨ p = -2) ∧
      2 * (tilt (amplitudes 2)).1 = 3 * (tilt (amplitudes 2)).2) ∧
    (horizonPairs = 67 ^ 2 ∧ horizonPairs = 4489) ∧
    (2840138 * (countHi * lnTwoHi 150) < 3 * piLo * unit * 10 ^ 128 ∧
      3 * piHi * unit * 10 ^ 128 < 2840139 * (countLo * lnTwoLo 150)) :=
  ⟨handednesses, excess_count, relic_price, tick_tilt, horizon_pairs, lambda_value⟩

end Cosmology

end ChainTheory
