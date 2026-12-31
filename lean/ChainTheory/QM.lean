import ChainTheory.Algebra

/- ChainTheory.QM: Part I, quantum mechanics from the swap, at ranks 2 to 4.
   Checks Sec. S4 (Measurement, Lemma "The swap's outcomes", Theorem "Knowability") and Sec. S3 (Events). -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part I. Quantum mechanics: the swap as a complete measurement, no signalling, envariance, and Tsirelson's bound -/

/-!
What this part checks, at the ranks the theory uses (2, 3, and 4):
(I1) The swap's outcomes. For links of ranks r and r', with s the smaller and L the larger, the s L matrices
  N_{x,k} = P D_k X^x of the Supplement (the swap as a complete measurement; its factor s^(-1/2) kept out) each satisfy
  N N^dagger = 1_s, a pair of rank s; they are trace-orthogonal, tr N^dagger N' = s for N = N' and 0 otherwise, so
  distinct outcomes do not interfere; and their projectors sum to s times the identity on the s L directions: the
  outcomes are complete, with no outcome that fails, so the swap loses no probability on its supports.
(I2) The swap. On two pairs |omega_r>_(ab) |omega_r'>_(cd), unnormalized, each outcome's remainder on (a, d),
  computed by contracting b and c with the outcome, is a pair of rank min(r, r'), its weight that of the outcome
  itself, s, against the state's r r': each outcome occurs with probability 1/(r r'), whatever the outcome.
(I3) No signalling. Summed over the outcomes, the state of (a, d) is the state it had before the swap, both computed
  from the four-qudit state, the second by partial trace; for one outcome a's own state is unchanged exactly when
  r <= r', so a's rank can fall for one outcome but not on the sum.
(I4) Local records. At equal ranks every outcome leaves each of the four qudits maximally mixed, the same for every
  outcome: no single qudit holds the swap's label, which its distilled pair holds.
(I5) Envariance. Every permutation of a pair's m directions, made at one end and undone at the other, and every
  phase D_k made at one end and conjugated at the other, leaves the pair ket unchanged; a plane of k of its m
  directions weighs k of m; a pair with unequal amplitudes is not restored after a swap by any permutation at its
  other end.
(I6) Tsirelson. On the qubit pair, with A_0 = Z, A_1 = X, and B'_0 = Z + X, B'_1 = Z - X, which are sqrt 2 times B_0
  and B_1, the operator C' = sqrt 2 C has expectation 4, so the CHSH value is 2 sqrt 2; (C'^2)^2 = 16 C'^2, so the
  eigenvalues of C'^2 are 0 and 16 and no state exceeds 2 sqrt 2 with these settings; and every assignment of
  definite values +1 or -1 gives at most 2, below 2 sqrt 2 since 16 > 8.
Numbers lie in Z[zeta], zeta a primitive twelfth root of unity, a + b zeta + c zeta^2 + d zeta^3 with
zeta^4 = zeta^2 - 1, which contains the square, cube, and fourth roots of unity; the computation is exact.
What rests on standard facts: that s L trace-orthogonal s x L matrices span them; that a state's weights are the
squared norms of its projections; Zurek's step from envariance to equal likelihood; and Tsirelson's bound for all
settings, C^2 = 4 - [A_0, A_1] (x) [B_0, B_1]. What rests on the paper: that the swap is this projection
(Proposition "Swap"; the Supplement's swap as a complete measurement) and that holders are uniform (Theorem "Knowability" (d)).
This part's main theorem depends on Part 0 alone.
-/

namespace QM

/-- A pair of rank s: the Gram matrix on the smaller side is the identity. -/
def isPair (m : CMat) : Bool :=
  if m.length ≤ cols m then mmul m (adj m) == ident m.length else mmul (adj m) m == ident (cols m)

/-! ## I1. The swap's outcomes -/

/-- N_{x,k} = P D_k X^x, s x L: the entry (i, j) is e^(2 pi i i k/s) where j + x = i mod L, else zero. -/
def outcome (s L x k : Nat) : CMat :=
  Mat.tabulate s L (fun i j => if (j + x) % L = i then Cyc.root s (i * k) else Cyc.zero)
def outcomes (s L : Nat) : List CMat :=
  (List.range L).flatMap fun x => (List.range s).map fun k => outcome s L x k

/-- The rank pairs s <= L the theory's links take. -/
def rankPairs : List (Nat × Nat) := [(2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4)]

def gramOk (s L : Nat) : Bool :=
  let ns := (outcomes s L).map vec
  (List.range ns.length).all fun p => (List.range ns.length).all fun q =>
    inner (ns.getD p []) (ns.getD q []) == (if p = q then Cyc.ofInt s else Cyc.zero)
def completeOk (s L : Nat) : Bool :=
  sumM (s * L) ((outcomes s L).map fun n => outer (vec n) (vec n)) == scale s (ident (s * L))

/-! ## I2-I3. The swap and no signalling -/

/-- The outcomes as matrices on (b, c), of dimensions r and r'. -/
def bcOutcomes (r r' : Nat) : List CMat :=
  if r ≤ r' then outcomes r r' else (outcomes r' r).map transpose
/-- The two pairs |omega_r>_(ab) |omega_r'>_(cd), unnormalized: the amplitude of |a b c d>. -/
def psi (a b c d : Nat) : Cyc := if a = b ∧ c = d then Cyc.one else Cyc.zero
def psiNorm (r r' : Nat) : Cyc :=
  Cyc.sum ((List.range r).flatMap fun a => (List.range r).flatMap fun b => (List.range r').flatMap fun c =>
    (List.range r').map fun d => Cyc.mul (Cyc.conj (psi a b c d)) (psi a b c d))
/-- The remainder on (a, d) of the outcome m on (b, c): <m|_(bc) psi. -/
def remainder (r r' : Nat) (m : CMat) : CMat :=
  Mat.tabulate r r' (fun a d => Cyc.sum ((List.range r).flatMap fun b => (List.range r').map fun c =>
    Cyc.mul (Cyc.conj (get m b c)) (psi a b c d)))
/-- The state of (a, d) before the swap: the partial trace of |psi><psi| over b and c. -/
def rhoAD (r r' : Nat) : CMat :=
  Mat.tabulate (r * r') (r * r') (fun p q =>
    Cyc.sum ((List.range r).flatMap fun b => (List.range r').map fun c =>
      Cyc.mul (psi (p / r') b c (p % r')) (Cyc.conj (psi (q / r') b c (q % r')))))
def frob (m : CMat) : Cyc := inner (vec m) (vec m)

def swapOk (r r' : Nat) : Bool :=
  psiNorm r r' == Cyc.ofInt (r * r') &&
  (bcOutcomes r r').all fun m =>
    let R := remainder r r' m
    isPair R && frob R == frob m && frob m == Cyc.ofInt (min r r')
def noSignalOk (r r' : Nat) : Bool :=
  sumM (r * r') ((bcOutcomes r r').map fun m => let R := vec (remainder r r' m); outer R R)
    == scale (min r r') (rhoAD r r') &&
  (bcOutcomes r r').all fun m =>
    let R := remainder r r' m
    (mmul R (adj R) == ident r) == decide (r ≤ r')

def ranks : List Nat := [2, 3, 4]

/-! ## I4. Local records -/

def localOk (d : Nat) : Bool :=
  (outcomes d d).all fun m => mmul m (adj m) == ident d && mmul (adj m) m == ident d

/-! ## I5. Envariance -/

/-- All permutations of [0, n), as lists of images. -/
def perms : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (perms n).flatMap fun p => (List.range (n + 1)).map fun i => p.take i ++ [n] ++ p.drop i
/-- The pair ket |omega_m>, unnormalized, as a vector over |i j> = i m + j. -/
def omega (m : Nat) : List Cyc := (List.range (m * m)).map fun p => if p / m = p % m then Cyc.one else Cyc.zero
/-- U (x) V applied to a vector over |i j>, U and V given entrywise. -/
def apply2 (m : Nat) (u v : Nat → Nat → Cyc) (w : List Cyc) : List Cyc :=
  (List.range (m * m)).map fun p => Cyc.sum ((List.range (m * m)).map fun q =>
    Cyc.mul (Cyc.mul (u (p / m) (q / m)) (v (p % m) (q % m))) (w.getD q Cyc.zero))
def permMat (p : List Nat) (i j : Nat) : Cyc := if p.getD j 0 = i then Cyc.one else Cyc.zero
def phase (m k : Nat) (i j : Nat) : Cyc := if i = j then Cyc.root m (i * k) else Cyc.zero
def phaseBar (m k : Nat) (i j : Nat) : Cyc := Cyc.conj (phase m k i j)
/-- All subsets of [0, m), as indicator lists. -/
def subsets : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (subsets n).flatMap fun s => [s ++ [false], s ++ [true]]
def planeWeight (m : Nat) (s : List Bool) : Cyc :=
  inner (omega m) (apply2 m (fun i j => if i = j ∧ s.getD i false then Cyc.one else Cyc.zero)
    (fun i j => if i = j then Cyc.one else Cyc.zero) (omega m))

def envarianceOk (m : Nat) : Bool :=
  (perms m).all (fun p => apply2 m (permMat p) (permMat p) (omega m) == omega m) &&
  (List.range m).all (fun k => apply2 m (phase m k) (phaseBar m k) (omega m) == omega m) &&
  inner (omega m) (omega m) == Cyc.ofInt m &&
  (subsets m).all (fun s => planeWeight m s == Cyc.ofInt (s.filter id).length)

/-- A qubit pair with unequal amplitudes, 2 on |00> and 1 on |11>. -/
def unequal : List Cyc := [Cyc.ofInt 2, Cyc.zero, Cyc.zero, Cyc.one]

/-! ## I6. Tsirelson -/

def pZ : Mat Int := [[1, 0], [0, -1]]
def pX : Mat Int := [[0, 1], [1, 0]]
def kronZ (a b : Mat Int) : Mat Int :=
  Mat.tabulate (a.length * b.length) ((a.getD 0 []).length * (b.getD 0 []).length)
    (fun i j => Mat.get 0 a (i / b.length) (j / (b.getD 0 []).length) *
      Mat.get 0 b (i % b.length) (j % (b.getD 0 []).length))
def addZ (a b : Mat Int) : Mat Int := List.zipWith (List.zipWith (· + ·)) a b
/-- C' = A_0 (x) (B'_0 + B'_1) + A_1 (x) (B'_0 - B'_1), with B'_0 = Z + X and B'_1 = Z - X. -/
def chsh : Mat Int :=
  let b0 := addZ pZ pX
  let b1 := Mat.subZ pZ pX
  addZ (addZ (kronZ pZ b0) (kronZ pZ b1)) (Mat.subZ (kronZ pX b0) (kronZ pX b1))
/-- The qubit pair |00> + |11>, unnormalized. -/
def phiPlus : List Int := [1, 0, 0, 1]
def expect (m : Mat Int) (v : List Int) : Int :=
  (List.zipWith (· * ·) v (m.map fun row => (List.zipWith (· * ·) row v).foldl (· + ·) 0)).foldl (· + ·) 0
def normZ (v : List Int) : Int := (v.map fun x => x * x).foldl (· + ·) 0
def signs : List Int := [1, -1]
def classicalMax : Int :=
  (signs.flatMap fun a0 => signs.flatMap fun a1 => signs.flatMap fun b0 => signs.map fun b1 =>
    a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1).foldl max (-100)

/-! ## I1-I6. The theorems -/

theorem outcome_counts : rankPairs.all (fun p => (outcomes p.1 p.2).length == p.1 * p.2) = true := by decide +kernel

theorem outcomes_are_pairs :
    rankPairs.all (fun p => (outcomes p.1 p.2).all fun n => mmul n (adj n) == ident p.1) = true := by decide +kernel

theorem outcomes_orthogonal_22 : gramOk 2 2 = true := by decide +kernel
theorem outcomes_orthogonal_23 : gramOk 2 3 = true := by decide +kernel
theorem outcomes_orthogonal_24 : gramOk 2 4 = true := by decide +kernel
theorem outcomes_orthogonal_33 : gramOk 3 3 = true := by decide +kernel
theorem outcomes_orthogonal_34 : gramOk 3 4 = true := by decide +kernel
theorem outcomes_orthogonal_44 : gramOk 4 4 = true := by decide +kernel

theorem outcomes_complete_22 : completeOk 2 2 = true := by decide +kernel
theorem outcomes_complete_23 : completeOk 2 3 = true := by decide +kernel
theorem outcomes_complete_24 : completeOk 2 4 = true := by decide +kernel
theorem outcomes_complete_33 : completeOk 3 3 = true := by decide +kernel
theorem outcomes_complete_34 : completeOk 3 4 = true := by decide +kernel
theorem outcomes_complete_44 : completeOk 4 4 = true := by decide +kernel

theorem swap_2 : ranks.all (fun r' => swapOk 2 r') = true := by decide +kernel
theorem swap_3 : ranks.all (fun r' => swapOk 3 r') = true := by decide +kernel
theorem swap_4 : ranks.all (fun r' => swapOk 4 r') = true := by decide +kernel

/-! ### Rank 4 in pieces

`no_signalling_44` and `envariance_4` are each checked in pieces, every piece a kernel decision of its own, and
assembled from them by rewriting alone (Part 0's `all_of_take_drop` and `beq_of_take_drop`): each whole exceeds 3 GB
of kernel memory. No signalling at (4, 4): the summed state, a 16 x 16 matrix, against 4 rho_AD in four bands of four
rows, and the outcomes' own condition in two halves of eight. Envariance at rank 4: the 24 permutations in four chunks
of six, the four phases, the norm, and the 16 planes in four chunks of four. -/

theorem no_signalling_44_sum_0 :
    ((sumM (4 * 4) ((bcOutcomes 4 4).map fun m => let R := vec (remainder 4 4 m); outer R R)).take 4 == (scale (min 4 4) (rhoAD 4 4)).take 4) = true := by decide +kernel
theorem no_signalling_44_sum_1 :
    (((sumM (4 * 4) ((bcOutcomes 4 4).map fun m => let R := vec (remainder 4 4 m); outer R R)).drop 4).take 4 == ((scale (min 4 4) (rhoAD 4 4)).drop 4).take 4) = true := by decide +kernel
theorem no_signalling_44_sum_2 :
    ((((sumM (4 * 4) ((bcOutcomes 4 4).map fun m => let R := vec (remainder 4 4 m); outer R R)).drop 4).drop 4).take 4 == (((scale (min 4 4) (rhoAD 4 4)).drop 4).drop 4).take 4) = true := by decide +kernel
theorem no_signalling_44_sum_3 :
    ((((sumM (4 * 4) ((bcOutcomes 4 4).map fun m => let R := vec (remainder 4 4 m); outer R R)).drop 4).drop 4).drop 4 == (((scale (min 4 4) (rhoAD 4 4)).drop 4).drop 4).drop 4) = true := by decide +kernel
theorem no_signalling_44_each_0 : ((bcOutcomes 4 4).take 8).all (fun m => let R := remainder 4 4 m; (mmul R (adj R) == ident 4) == decide (4 ≤ 4)) = true := by decide +kernel
theorem no_signalling_44_each_1 : ((bcOutcomes 4 4).drop 8).all (fun m => let R := remainder 4 4 m; (mmul R (adj R) == ident 4) == decide (4 ≤ 4)) = true := by decide +kernel

theorem envariance_4_perms_0 : ((perms 4).take 6).all (fun p => apply2 4 (permMat p) (permMat p) (omega 4) == omega 4) = true := by decide +kernel
theorem envariance_4_perms_1 : (((perms 4).drop 6).take 6).all (fun p => apply2 4 (permMat p) (permMat p) (omega 4) == omega 4) = true := by decide +kernel
theorem envariance_4_perms_2 : ((((perms 4).drop 6).drop 6).take 6).all (fun p => apply2 4 (permMat p) (permMat p) (omega 4) == omega 4) = true := by decide +kernel
theorem envariance_4_perms_3 : ((((perms 4).drop 6).drop 6).drop 6).all (fun p => apply2 4 (permMat p) (permMat p) (omega 4) == omega 4) = true := by decide +kernel
theorem envariance_4_phases : (List.range 4).all (fun k => apply2 4 (phase 4 k) (phaseBar 4 k) (omega 4) == omega 4) = true := by decide +kernel
theorem envariance_4_norm : (inner (omega 4) (omega 4) == Cyc.ofInt 4) = true := by decide +kernel
theorem envariance_4_planes_0 : ((subsets 4).take 4).all (fun s => planeWeight 4 s == Cyc.ofInt (s.filter id).length) = true := by decide +kernel
theorem envariance_4_planes_1 : (((subsets 4).drop 4).take 4).all (fun s => planeWeight 4 s == Cyc.ofInt (s.filter id).length) = true := by decide +kernel
theorem envariance_4_planes_2 : ((((subsets 4).drop 4).drop 4).take 4).all (fun s => planeWeight 4 s == Cyc.ofInt (s.filter id).length) = true := by decide +kernel
theorem envariance_4_planes_3 : ((((subsets 4).drop 4).drop 4).drop 4).all (fun s => planeWeight 4 s == Cyc.ofInt (s.filter id).length) = true := by decide +kernel

theorem no_signalling_2 : ranks.all (fun r' => noSignalOk 2 r') = true := by decide +kernel
theorem no_signalling_3 : ranks.all (fun r' => noSignalOk 3 r') = true := by decide +kernel
theorem no_signalling_42 : noSignalOk 4 2 = true := by decide +kernel
theorem no_signalling_43 : noSignalOk 4 3 = true := by decide +kernel
theorem no_signalling_44 : noSignalOk 4 4 = true := by
  rw [noSignalOk, Bool.and_eq_true]
  exact ⟨beq_of_take_drop 4 _ _ no_signalling_44_sum_0 (beq_of_take_drop 4 _ _ no_signalling_44_sum_1
      (beq_of_take_drop 4 _ _ no_signalling_44_sum_2 no_signalling_44_sum_3)),
    all_of_take_drop 8 _ _ no_signalling_44_each_0 no_signalling_44_each_1⟩

theorem local_records : ranks.all localOk = true := by decide +kernel

theorem envariance_2 : envarianceOk 2 = true := by decide +kernel
theorem envariance_3 : envarianceOk 3 = true := by decide +kernel
theorem envariance_4 : envarianceOk 4 = true := by
  rw [envarianceOk, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨⟨all_of_take_drop 6 _ _ envariance_4_perms_0 (all_of_take_drop 6 _ _ envariance_4_perms_1 (all_of_take_drop 6 _ _ envariance_4_perms_2 (envariance_4_perms_3))), envariance_4_phases⟩, envariance_4_norm⟩,
    all_of_take_drop 4 _ _ envariance_4_planes_0 (all_of_take_drop 4 _ _ envariance_4_planes_1 (all_of_take_drop 4 _ _ envariance_4_planes_2 (envariance_4_planes_3)))⟩

theorem unequal_not_restored :
    (perms 2).all (fun p => apply2 2 (permMat [1, 0]) (permMat p) unequal != unequal) = true := by decide +kernel

theorem tsirelson :
    expect chsh phiPlus = 4 * normZ phiPlus ∧ normZ phiPlus = 2 ∧
    Mat.mulZ (Mat.mulZ chsh chsh) (Mat.mulZ chsh chsh) = Mat.scaleZ 16 (Mat.mulZ chsh chsh) ∧
    classicalMax = 2 ∧ (16 : Int) > 8 := by decide +kernel

theorem main :
    rankPairs.all (fun p => (outcomes p.1 p.2).all fun n => mmul n (adj n) == ident p.1) = true ∧
    (gramOk 2 2 && gramOk 2 3 && gramOk 2 4 && gramOk 3 3 && gramOk 3 4 && gramOk 4 4) = true ∧
    (completeOk 2 2 && completeOk 2 3 && completeOk 2 4 && completeOk 3 3 && completeOk 3 4 && completeOk 4 4) = true ∧
    (ranks.all (fun r' => swapOk 2 r') && ranks.all (fun r' => swapOk 3 r') && ranks.all (fun r' => swapOk 4 r')) = true ∧
    (ranks.all (fun r' => noSignalOk 2 r') && ranks.all (fun r' => noSignalOk 3 r') &&
      noSignalOk 4 2 && noSignalOk 4 3 && noSignalOk 4 4) = true ∧
    ranks.all localOk = true ∧
    (envarianceOk 2 && envarianceOk 3 && envarianceOk 4) = true ∧
    (expect chsh phiPlus = 4 * normZ phiPlus ∧ classicalMax = 2) := by
  refine ⟨outcomes_are_pairs, ?_, ?_, ?_, ?_, local_records, ?_, ⟨tsirelson.1, tsirelson.2.2.2.1⟩⟩
  · simp only [outcomes_orthogonal_22, outcomes_orthogonal_23, outcomes_orthogonal_24, outcomes_orthogonal_33,
      outcomes_orthogonal_34, outcomes_orthogonal_44, Bool.and_self]
  · simp only [outcomes_complete_22, outcomes_complete_23, outcomes_complete_24, outcomes_complete_33,
      outcomes_complete_34, outcomes_complete_44, Bool.and_self]
  · simp only [swap_2, swap_3, swap_4, Bool.and_self]
  · simp only [no_signalling_2, no_signalling_3, no_signalling_42, no_signalling_43, no_signalling_44, Bool.and_self]
  · simp only [envariance_2, envariance_3, envariance_4, Bool.and_self]

/-! ### The enumerated families as single statements (each from its cases, with no further computation) -/

theorem outcomes_orthogonal :
    type_of% outcomes_orthogonal_22 ∧ type_of% outcomes_orthogonal_23 ∧ type_of% outcomes_orthogonal_24 ∧
    type_of% outcomes_orthogonal_33 ∧ type_of% outcomes_orthogonal_34 ∧ type_of% outcomes_orthogonal_44 :=
  ⟨outcomes_orthogonal_22, outcomes_orthogonal_23, outcomes_orthogonal_24, outcomes_orthogonal_33,
    outcomes_orthogonal_34, outcomes_orthogonal_44⟩

theorem outcomes_complete :
    type_of% outcomes_complete_22 ∧ type_of% outcomes_complete_23 ∧ type_of% outcomes_complete_24 ∧
    type_of% outcomes_complete_33 ∧ type_of% outcomes_complete_34 ∧ type_of% outcomes_complete_44 :=
  ⟨outcomes_complete_22, outcomes_complete_23, outcomes_complete_24, outcomes_complete_33, outcomes_complete_34,
    outcomes_complete_44⟩

theorem swaps : type_of% swap_2 ∧ type_of% swap_3 ∧ type_of% swap_4 := ⟨swap_2, swap_3, swap_4⟩

theorem no_signalling :
    type_of% no_signalling_2 ∧ type_of% no_signalling_3 ∧ type_of% no_signalling_42 ∧ type_of% no_signalling_43 ∧
    type_of% no_signalling_44 :=
  ⟨no_signalling_2, no_signalling_3, no_signalling_42, no_signalling_43, no_signalling_44⟩

theorem envariance : type_of% envariance_2 ∧ type_of% envariance_3 ∧ type_of% envariance_4 :=
  ⟨envariance_2, envariance_3, envariance_4⟩

/-! ## I7. Which ends absorb a swap's outcome, and an effect on more than two ends

(a) An end of a (d, d') link at a site of dimension d has a support of dimension min(d, d'), and a change of basis at the site
absorbs the outcome's transporter only where that support spans the site: at a qubit every end's, at a qutrit every end's
but a qubit link's, at a ququart only a (4, 4) link's (the Supplement, the swap's conditions and the proof of Proposition "Swap").
(b) An effect on more than two ends that is no product of pair projections keeps no configuration. Four qubit ends,
each one end of a pair, projected onto GHZ leave their partners in GHZ's conjugate (GHZ itself, its entries real),
unnormalized; every two of the partners have a mixed reduced state, tr rho^2 < (tr rho)^2, so no pairing of the four
makes them a product of pairs; and for three ends every one partner's state is mixed, so no pair with a single. As a
control, two pairs, a product over a pairing, have a pure reduced state on each of their pairs. Entries in
Z[zeta_12] (`Cyc`), exact.
What rests on the Supplement: that a change of basis absorbs exactly where the support spans the site, and that 'nothing but
pairs' excludes the remainder; the general identity (<Phi|_A (x) 1) prod_i |omega>_(a_i b_i) = |conj Phi>_B is checked
here at four qubits only. -/

/-- An end's support spans a site of dimension d, the end's link being of the type (d, d'). -/
def spansSite (d d' : Nat) : Bool := min d d' == d

theorem absorbing_ends :
    ([2, 3, 4].map fun d => [2, 3, 4].filter (spansSite d)) = [[2, 3, 4], [3, 4], [4]] := by decide +kernel

/-- The index of an n-qubit basis state from its bits, most significant first. -/
def bitsIdx (bs : List Nat) : Nat := bs.foldl (fun acc x => 2 * acc + x) 0
/-- The position of q in a list (its length if absent). -/
def posOf : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, q => if x == q then 0 else posOf xs q + 1
/-- The bits of an n-qubit basis state with `a`'s bits at the positions `keep`, in their order, and `c`'s at the others. -/
def placeBits (n : Nat) (keep : List Nat) (a c : Nat) : List Nat :=
  let others := (List.range n).filter (fun q => !keep.contains q)
  (List.range n).map fun q =>
    if keep.contains q then a / 2 ^ (keep.length - 1 - posOf keep q) % 2
    else c / 2 ^ (others.length - 1 - posOf others q) % 2

/-- GHZ on n qubits, unnormalized: one at all zeros and at all ones. -/
def ghz (n : Nat) : List Cyc :=
  (List.range (2 ^ n)).map fun i => if i = 0 ∨ i + 1 = 2 ^ n then Cyc.one else Cyc.zero
/-- Two qubit pairs on (0, 1) and (2, 3), unnormalized: the control. -/
def twoPairs : List Cyc :=
  (List.range 16).map fun i => if i / 8 = i / 4 % 2 ∧ i / 2 % 2 = i % 2 then Cyc.one else Cyc.zero

/-- The reduced state of an n-qubit vector on the qubits `keep`, unnormalized: rho_ab = sum_c psi(a c) conj psi(b c). -/
def reducedOn (n : Nat) (keep : List Nat) (psi : List Cyc) : CMat :=
  let m := 2 ^ keep.length
  Mat.tabulate m m fun a b => Cyc.sum ((List.range (2 ^ (n - keep.length))).map fun c =>
    Cyc.mul (psi.getD (bitsIdx (placeBits n keep a c)) Cyc.zero)
      (Cyc.conj (psi.getD (bitsIdx (placeBits n keep b c)) Cyc.zero)))

def traceC (m : CMat) : Cyc := Cyc.sum ((List.range m.length).map fun i => get m i i)
/-- A state is pure exactly when tr rho^2 = (tr rho)^2. -/
def isPure (m : CMat) : Bool := traceC (mmul m m) == Cyc.mul (traceC m) (traceC m)

/-- n pairs (a_i, b_i), unnormalized: the amplitude of |a>|b>, a and b each n bits, one exactly where a_i = b_i for
every i. -/
def pairsAmp (n a b : Nat) : Cyc :=
  if (List.range n).all (fun i => a / 2 ^ i % 2 == b / 2 ^ i % 2) then Cyc.one else Cyc.zero
/-- The far ends' remainder when the near ends of n pairs are projected onto phi: <phi|_a, summed over a. -/
def farRemainder (n : Nat) (phi : List Cyc) : List Cyc :=
  (List.range (2 ^ n)).map fun b => Cyc.sum ((List.range (2 ^ n)).map fun a =>
    Cyc.mul (Cyc.conj (phi.getD a Cyc.zero)) (pairsAmp n a b))

/-- Projecting four near ends onto GHZ leaves the far ends in GHZ's conjugate. -/
theorem ghz_remainder : farRemainder 4 (ghz 4) = (ghz 4).map Cyc.conj := by decide +kernel

/-- No pairing of GHZ's four qubits is a product of pairs: every two have a mixed state; no pair with a single of
three; and the test separates, two pairs being pure on each of their pairs and mixed across them. -/
theorem ghz_effect_no_pairing :
    [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]].all (fun p => !isPure (reducedOn 4 p (ghz 4))) = true ∧
    [[0], [1], [2]].all (fun p => !isPure (reducedOn 3 p (ghz 3))) = true ∧
    (isPure (reducedOn 4 [0, 1] twoPairs) && isPure (reducedOn 4 [2, 3] twoPairs) &&
      !isPure (reducedOn 4 [0, 2] twoPairs)) = true := by decide +kernel

/-! ## I8. Intermediate qubits and their parity (Sec. S9, Fields; Sec. S14, the W's unit)

Along a line of links joined at intermediate qubits (`relay` in the names here), a link's two ends are of opposite orientations, and a qubit
that joins like ends passes the orientation across while one that joins unlike ends reverses it, so the line's last end differs in
orientation from its first exactly when an even number of these qubits join like ends: a parity, a Z_2 flux. Checked on every line of up to
ten of them. Which two ends the paper's distilled pair joins is the paper's interpretation of the line; the parity is what is checked. A
site's pairings, the Supplement's Lemma "Balance", are Part D's. -/

/-- The orientation of a line's last end, from its first end's `t`, crossing links and intermediate qubits in turn (`true` one that joins
like ends). -/
def farType (t : Bool) : List Bool → Bool
  | [] => !t
  | like :: rest => farType (if like then !t else t) rest

/-- Every line of n intermediate qubits. -/
def relayLines : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (relayLines n).flatMap fun l => [false :: l, true :: l]

theorem relay_parity :
    ((List.range 11).flatMap relayLines).all (fun rs =>
      [false, true].all fun t => (farType t rs != t) == (rs.countP id % 2 == 0)) = true := by decide +kernel

end QM

end ChainTheory
