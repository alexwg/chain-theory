import ChainTheory.Algebra

/- ChainTheory.Spacetime: Part J, the interval, SL(2,C), and the massless polarizations.
   Checks Sec. S7 (Spacetime) and the pairings of Sec. S2 (Lemma "Lorentz group at a qubit end"). -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part J. Spacetime: the interval, SL(2,C), like-end pairings, and the massless polarizations -/

/-!
What this part checks:
(J1) A qubit's Hermitian operator X = [[t + z, x - i y], [x + i y, t - z]] has det X = t^2 - x^2 - y^2 - z^2: the
  interval, of signature (1, 3), for all integers t, x, y, z.
(J2) For all 2 x 2 matrices A and X, det(A X A^dagger) = |det A|^2 det X, and A X A^dagger is Hermitian when X is; A and
  -A act alike. So SL(2,C) keeps the interval and covers its image twice. These are polynomial identities with
  integer coefficients, proved for all Gaussian-integer entries, an infinite domain, so they hold as polynomial
  identities and therefore for complex entries; and A^T epsilon A = (det A) epsilon, so epsilon is kept by
  determinant one.
(J3) The pairings that changes of basis keep, counted as the bilinear forms B annihilated by every generator X of the
  group's Lie algebra: of like ends, X^T B + B X = 0; of a ket end with a bra end, X^T B - B X^T = 0. Under every
  change of basis of determinant one (sl(d)), like ends keep one pairing at d = 2 and none at d = 3 and 4; under every
  change of basis (gl(d)), like ends keep none and a ket with a bra keeps one, at d = 2, 3, and 4.
(J4) With eta = diag(1, -1, ..., -1) in D dimensions and the null momentum k = (1, 0, ..., 0, 1): a massless vector's
  polarizations, epsilon with k.epsilon = 0 modulo epsilon + c k, number D - 2, and a massless symmetric tensor's,
  h with k^mu h_(mu nu) = 0 and eta^(mu nu) h_(mu nu) = 0 modulo the gauge h + k xi + xi k that keeps those, number
  D(D - 3)/2: two each in 3 + 1, checked for D = 3 to 6. The count is the transverse-traceless dimension, from the
  constraints' rank, less the gauge's dimension within it, from the rank of the constraints on the gauge's image; the
  gauge map is injective (its rank is D).
What rests on standard facts: that a Lie group's connected invariants are those its algebra annihilates; that a
massless field's physical polarizations are its constrained components modulo gauge. What rests on the paper: that
the interval is taken from a qubit's records (Sec. S7), that the ticks' carrier has spin 2 and the photon spin 1.
This part's main theorem depends on Part 0 alone.
-/

namespace Spacetime

/-! ## J1-J2. The interval and SL(2,C) -/


/-- A qubit's Hermitian operator, t + x sigma_x + y sigma_y + z sigma_z. -/
def herm (t x y z : Int) : M2 := ⟨⟨t + z, 0⟩, ⟨x, -y⟩, ⟨x, y⟩, ⟨t - z, 0⟩⟩
/-- The pairing of like qubit ends, epsilon. -/
def eps : M2 := ⟨GI.zero, GI.one, GI.neg GI.one, GI.zero⟩

theorem interval (t x y z : Int) : (herm t x y z).det = ⟨t * t - x * x - y * y - z * z, 0⟩ := by
  simp only [herm, M2.det, GI.sub, GI.add, GI.neg, GI.mul, GI.mk.injEq]; constructor <;> grind

theorem herm_hermitian (t x y z : Int) : (herm t x y z).adj = herm t x y z := by
  simp only [herm, M2.adj, GI.conj, M2.mk.injEq, GI.mk.injEq]; grind

theorem det_mul (P Q : M2) : (P.mul Q).det = GI.mul P.det Q.det := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := P
  obtain ⟨⟨e1, e2⟩, ⟨f1, f2⟩, ⟨g1, g2⟩, ⟨h1, h2⟩⟩ := Q
  simp only [M2.mul, M2.det, GI.sub, GI.add, GI.neg, GI.mul, GI.mk.injEq]; constructor <;> grind

theorem det_adj (P : M2) : P.adj.det = GI.conj P.det := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := P
  simp only [M2.adj, M2.det, GI.conj, GI.sub, GI.add, GI.neg, GI.mul, GI.mk.injEq]; constructor <;> grind

theorem adj_mul (P Q : M2) : (P.mul Q).adj = Q.adj.mul P.adj := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := P
  obtain ⟨⟨e1, e2⟩, ⟨f1, f2⟩, ⟨g1, g2⟩, ⟨h1, h2⟩⟩ := Q
  simp only [M2.mul, M2.adj, GI.conj, GI.add, GI.mul, M2.mk.injEq, GI.mk.injEq]; grind

theorem adj_adj (P : M2) : P.adj.adj = P := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := P
  simp only [M2.adj, GI.conj, M2.mk.injEq, GI.mk.injEq]; grind

theorem mul_assoc2 (P Q R : M2) : (P.mul Q).mul R = P.mul (Q.mul R) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := P
  obtain ⟨⟨e1, e2⟩, ⟨f1, f2⟩, ⟨g1, g2⟩, ⟨h1, h2⟩⟩ := Q
  obtain ⟨⟨i1, i2⟩, ⟨j1, j2⟩, ⟨k1, k2⟩, ⟨l1, l2⟩⟩ := R
  simp only [M2.mul, GI.add, GI.mul, M2.mk.injEq, GI.mk.injEq]; grind

theorem norm_conj (u v : GI) : GI.mul (GI.mul u v) (GI.conj u) = GI.mul (GI.ofInt (GI.normSq u)) v := by
  obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v
  simp only [GI.mul, GI.conj, GI.ofInt, GI.normSq, GI.mk.injEq]; constructor <;> grind

/-- The interval scales by |det A|^2. -/
theorem keeps_interval_scaled (A X : M2) :
    ((A.mul X).mul A.adj).det = GI.mul (GI.ofInt (GI.normSq A.det)) X.det := by
  rw [det_mul, det_mul, det_adj, norm_conj]

/-- SL(2,C) keeps the interval of every Hermitian X. -/
theorem sl2_keeps_interval (A : M2) (h : A.det = GI.one) (t x y z : Int) :
    ((A.mul (herm t x y z)).mul A.adj).det = ⟨t * t - x * x - y * y - z * z, 0⟩ := by
  rw [keeps_interval_scaled, h, interval]
  simp only [GI.one, GI.normSq, GI.ofInt, GI.mul, GI.mk.injEq]; constructor <;> grind

/-- A X A^dagger is Hermitian when X is. -/
theorem stays_hermitian (A X : M2) (hX : X.adj = X) : ((A.mul X).mul A.adj).adj = (A.mul X).mul A.adj := by
  rw [adj_mul, adj_adj, adj_mul, hX, mul_assoc2]

/-- A and -A act alike: the map is two to one. -/
theorem double_cover (A X : M2) : (A.neg.mul X).mul A.neg.adj = (A.mul X).mul A.adj := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := A
  obtain ⟨⟨e1, e2⟩, ⟨f1, f2⟩, ⟨g1, g2⟩, ⟨h1, h2⟩⟩ := X
  simp only [M2.mul, M2.neg, M2.adj, GI.conj, GI.neg, GI.add, GI.mul, M2.mk.injEq, GI.mk.injEq]; grind

/-- A^T epsilon A = (det A) epsilon: determinant one keeps the pairing of like qubit ends. -/
theorem eps_kept (A : M2) : (A.transpose.mul eps).mul A = M2.smul A.det eps := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := A
  simp only [M2.mul, M2.transpose, M2.smul, M2.det, eps, GI.zero, GI.one, GI.neg, GI.sub, GI.add, GI.mul,
    M2.mk.injEq, GI.mk.injEq]; grind

/-! ## J3. Pairings kept by changes of basis -/

/-- The elementary matrix E_ij of size d. -/
def elem (i j : Nat) (p q : Nat) : Int := if p = i ∧ q = j then 1 else 0
/-- Generators of gl(d): every E_ij. -/
def glGens (d : Nat) : List (Nat → Nat → Int) :=
  (List.range d).flatMap fun i => (List.range d).map fun j => elem i j
/-- Generators of sl(d): E_ij for i ≠ j, and E_ii - E_(i+1)(i+1). -/
def slGens (d : Nat) : List (Nat → Nat → Int) :=
  ((List.range d).flatMap fun i => ((List.range d).filter (· ≠ i)).map fun j => elem i j) ++
  ((List.range (d - 1)).map fun i => fun p q => elem i i p q - elem (i + 1) (i + 1) p q)
/-- The constraint rows on B (its entries B_pq at p d + q): like ends, (X^T B + B X)_ab = 0. -/
def likeRows (d : Nat) (gens : List (Nat → Nat → Int)) : List (List Int) :=
  gens.flatMap fun X => (List.range (d * d)).map fun ab =>
    (List.range (d * d)).map fun pq =>
      let a := ab / d; let b := ab % d; let p := pq / d; let q := pq % d
      (if q = b then X p a else 0) + (if p = a then X q b else 0)
/-- Ket with bra: (X^T B - B X^T)_ab = 0. -/
def ketBraRows (d : Nat) (gens : List (Nat → Nat → Int)) : List (List Int) :=
  gens.flatMap fun X => (List.range (d * d)).map fun ab =>
    (List.range (d * d)).map fun pq =>
      let a := ab / d; let b := ab % d; let p := pq / d; let q := pq % d
      (if q = b then X p a else 0) - (if p = a then X b q else 0)
/-- The number of independent kept pairings: the dimension of the constraints' null space. -/
def kept (d : Nat) (rows : List (List Int)) : Nat := d * d - rank rows

theorem like_ends_sl : kept 2 (likeRows 2 (slGens 2)) = 1 ∧ kept 3 (likeRows 3 (slGens 3)) = 0 ∧
    kept 4 (likeRows 4 (slGens 4)) = 0 := by decide +kernel
theorem like_ends_gl : kept 2 (likeRows 2 (glGens 2)) = 0 ∧ kept 3 (likeRows 3 (glGens 3)) = 0 ∧
    kept 4 (likeRows 4 (glGens 4)) = 0 := by decide +kernel
theorem ket_bra_gl : kept 2 (ketBraRows 2 (glGens 2)) = 1 ∧ kept 3 (ketBraRows 3 (glGens 3)) = 1 ∧
    kept 4 (ketBraRows 4 (glGens 4)) = 1 := by decide +kernel

/-! ## J4. The massless polarizations -/

def etaD (mu : Nat) : Int := if mu = 0 then 1 else -1
/-- The null momentum k = (1, 0, ..., 0, 1), its upper components. -/
def kUp (D mu : Nat) : Int := if mu = 0 ∨ mu + 1 = D then 1 else 0
def kLow (D mu : Nat) : Int := etaD mu * kUp D mu

/-- A vector's constraint, k^mu eps_mu = 0 (eps lower), and its gauge, eps + c k (lower). -/
def vecRows (D : Nat) : List (List Int) := [(List.range D).map fun mu => kUp D mu]
def vecGauge (D : Nat) : List (List Int) := [(List.range D).map fun mu => kLow D mu]
/-- The polarizations: the constrained dimension less the gauge's dimension within it. -/
def dot (u v : List Int) : Int := (List.zipWith (· * ·) u v).foldl (· + ·) 0
def polarizations (n : Nat) (rows gauge : List (List Int)) : Nat :=
  (n - rank rows) - (gauge.length - rank (rows.map fun r => gauge.map fun g => dot r g))

/-- A symmetric tensor's components h_(alpha beta), alpha <= beta. -/
def comps (D : Nat) : List (Nat × Nat) := (List.range D).flatMap fun a => ((List.range D).filter (a ≤ ·)).map fun b => (a, b)
def compOf (mu nu : Nat) : Nat × Nat := (min mu nu, max mu nu)
/-- Transversality k^mu h_(mu nu) = 0 for each nu, and the trace eta^(mu nu) h_(mu nu) = 0. -/
def tensorRows (D : Nat) : List (List Int) :=
  ((List.range D).map fun nu => (comps D).map fun c =>
    ((List.range D).map fun mu => if compOf mu nu = c then kUp D mu else 0).foldl (· + ·) 0) ++
  [(comps D).map fun c => if c.1 = c.2 then etaD c.1 else 0]
/-- The gauge's images, h_(mu nu) = k_mu xi_nu + xi_mu k_nu for xi the unit vectors. -/
def tensorGauge (D : Nat) : List (List Int) :=
  (List.range D).map fun rho => (comps D).map fun c =>
    kLow D c.1 * (if c.2 = rho then 1 else 0) + (if c.1 = rho then 1 else 0) * kLow D c.2

theorem gauge_injective : [3, 4, 5, 6].all (fun D => rank (tensorGauge D) == D) = true := by decide +kernel

theorem photon_polarizations :
    [3, 4, 5, 6].all (fun D => polarizations D (vecRows D) (vecGauge D) == D - 2) = true := by decide +kernel

theorem graviton_polarizations :
    [3, 4, 5, 6].all (fun D => polarizations (comps D).length (tensorRows D) (tensorGauge D) == D * (D - 3) / 2)
      = true := by decide +kernel

theorem two_in_four :
    polarizations 4 (vecRows 4) (vecGauge 4) = 2 ∧ polarizations (comps 4).length (tensorRows 4) (tensorGauge 4) = 2 := by
  decide +kernel

theorem main :
    (∀ t x y z : Int, (herm t x y z).det = ⟨t * t - x * x - y * y - z * z, 0⟩) ∧
    (∀ A : M2, A.det = GI.one → ∀ t x y z : Int,
      ((A.mul (herm t x y z)).mul A.adj).det = ⟨t * t - x * x - y * y - z * z, 0⟩) ∧
    (∀ A X : M2, (A.neg.mul X).mul A.neg.adj = (A.mul X).mul A.adj) ∧
    (kept 2 (likeRows 2 (slGens 2)) = 1 ∧ kept 3 (likeRows 3 (slGens 3)) = 0 ∧ kept 4 (likeRows 4 (slGens 4)) = 0) ∧
    (polarizations 4 (vecRows 4) (vecGauge 4) = 2 ∧ polarizations (comps 4).length (tensorRows 4) (tensorGauge 4) = 2) :=
  ⟨interval, sl2_keeps_interval, double_cover, like_ends_sl, two_in_four⟩

end Spacetime

end ChainTheory
