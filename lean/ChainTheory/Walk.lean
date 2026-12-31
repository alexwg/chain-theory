import ChainTheory.Algebra

/- ChainTheory.Walk: Part N, the walk of a body: one hop (`tick` in the names here), the step on a sector, the path (`track`).
   Checks Sec. S8 (Motion) and Sec. S9 (Fields), as polynomial identities. -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part N. The walk: one hop, the step on a sector, and the path's Hamiltonian -/

/-!
What this part checks, as matrix identities whose entries' real and imaginary parts are polynomials with integer
coefficients in the real parameters c, s, a, b, p, m, E, P, proved for every integer value of those parameters, an
infinite domain, so the polynomials agree and the identities hold for every real value; c, s stand for cos theta,
sin theta, and so on, and "on the circles" means c^2 + s^2 = 1 and the like:
(N1) One hop on the line, U(k) = diag(e^(-ik), e^(ik)) e^(-i theta sigma_x), with e^(-ik) = ck - i sk: tr U = 2 c ck,
  det U = (c^2 + s^2)(ck^2 + sk^2), and U U^dagger = det U times the identity. On the circles U is unitary of
  determinant one, so its eigenvalues are e^(+-i omega) with cos omega = cos theta cos k.
(N2) The step on a sector, W = e^(i theta X (x) 1) diag(U, U^dagger) on C^2 of the docks (Z = +1 at the ket dock)
  times C^2 of the spin, with U = a - i b.sigma (a = cos|p|, b = sin|p| p-hat): W = a c - i K', with K' = alpha'.b + beta s a, alpha'_k = (c
  Z + s Y) (x) sigma_k, and beta = -X (x) 1; W(-U) = -W(U); K'^2 = ((c^2 + s^2)|b|^2 + s^2 a^2) times the identity; W W^dagger = (c^2 +
  s^2)(a^2 + |b|^2) times the identity; and W^2 (a c + i K') = (c^2 + s^2)(a^2 + |b|^2)(a c - i K'). On the circles, where a c != 0 (|p| and
  |theta| below pi/2), with K = K'/(a c) = alpha'.P + beta M, P = tan|p| p-hat / cos theta, and M = tan theta, the last is W^2 (1 + i K) = 1
  - i K, and (1 + i K)(1 - i K) = 1 + P^2 + M^2 by the identity for K'^2, so W^2 = (1 - i K)(1 + i K)^(-1): the walk's two-hop step is the
  Cayley transform of Dirac's free Hamiltonian K, exactly, alpha' and beta anticommuting and squaring to one by the identity for K'^2.
(N3) The path. H = (Z (x) sigma).p + m X (x) 1 has H^2 = (|p|^2 + m^2) times the identity and commutes with
  1 (x) sigma.p, so it keeps helicity; along p = (0, 0, P) it keeps each spin along p-hat and is P Z + m X on the docks
  at helicity +1 and -P Z + m X at helicity -1 (track_on_helicity), so on a helicity h it is P Z + m X with P = h|p|;
  and the dock vector v = (E + P, m) has H v - E v = (P^2 + m^2 - E^2, 0): on the shell E^2 = P^2 + m^2, v is the state
  of energy E (v != 0 unless m = 0 and E = -P), its dock weights (E + P)^2 at the ket dock and m^2 at the bra dock, with (E + P)^2 (E - P) -
  m^2 (E + P) = (E + P)(E^2 - P^2 - m^2), so on the shell they are in the ratio (E + P) : (E - P), equal at rest.
What rests on standard facts: that a polynomial with integer coefficients vanishing at every integer point vanishes
identically, so the identities hold for real parameters and alpha' and beta's anticommutators follow from the identity
for K'^2; the cosine and sine of an angle lie on the circle; that rotating p-hat to the third axis carries the path's H on a
helicity to its form along that axis; a 2 x 2 unitary of determinant one has eigenvalues e^(+-i omega) with
2 cos omega its trace. What rests on the paper: the walk W and the path's H (Supplement, "The walk" and "The walk's field
theory"), the ket dock as Z = +1, and the covariant variables E = tan omega, P, M.
This part's main theorem depends on Part 0 alone, Part J's 2 x 2 matrices (`Spacetime.M2`) and this part's 4 x 4
matrices (`M4`) being in the Algebra module.
-/

namespace Walk

open Spacetime (M2)


/-! ## N1. One hop on the line -/

/-- U(k) = diag(ck - i sk, ck + i sk) (c - i s sigma_x). -/
def tick (c s ck sk : Int) : M2 :=
  M2.mul ⟨⟨ck, -sk⟩, GI.zero, GI.zero, ⟨ck, sk⟩⟩ (add2 (sc2 (gi c) one2) (sc2 (iI (-s)) pX))

theorem tick_trace (c s ck sk : Int) : tr2 (tick c s ck sk) = gi (2 * c * ck) := by
  simp only [tick, tr2, M2.mul, add2, sc2, M2.smul, one2, pX, gi, iI, GI.ofInt, GI.add, GI.mul, GI.zero, GI.one,
    GI.mk.injEq]; constructor <;> grind

theorem tick_det (c s ck sk : Int) : (tick c s ck sk).det = gi ((c * c + s * s) * (ck * ck + sk * sk)) := by
  simp only [tick, M2.det, M2.mul, add2, sc2, M2.smul, one2, pX, gi, iI, GI.ofInt, GI.add, GI.sub, GI.neg, GI.mul,
    GI.zero, GI.one, GI.mk.injEq]; constructor <;> grind

theorem tick_unitary (c s ck sk : Int) :
    M2.mul (tick c s ck sk) (tick c s ck sk).adj = sc2 (gi ((c * c + s * s) * (ck * ck + sk * sk))) one2 := by
  simp only [tick, M2.adj, M2.mul, add2, sc2, M2.smul, one2, pX, gi, iI, GI.ofInt, GI.conj, GI.add, GI.mul, GI.zero,
    GI.one, M2.mk.injEq, GI.mk.injEq]; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> grind


/-! ## N2. The step on a sector -/

/-- U = a - i b.sigma. -/
def spinU (a b1 b2 b3 : Int) : M2 := add2 (sc2 (gi a) one2) (sc2 (iI (-1)) (sdot b1 b2 b3))
/-- W = e^(i theta X (x) 1) diag(U, U^dagger), with e^(i theta X) = c + i s X. -/
def step (c s a b1 b2 b3 : Int) : M4 :=
  M4.mul (M4.kron (add2 (sc2 (gi c) one2) (sc2 (iI s) pX)) one2)
    ⟨spinU a b1 b2 b3, zero2, zero2, (spinU a b1 b2 b3).adj⟩
/-- K' = alpha'.b + beta s a, alpha'_k = (c Z + s Y) (x) sigma_k, beta = -X (x) 1. -/
def kprime (c s a b1 b2 b3 : Int) : M4 :=
  M4.add (M4.kron (add2 (sc2 (gi c) pZ) (sc2 (gi s) pY)) (sdot b1 b2 b3)) (M4.kron (sc2 (gi (-(s * a))) pX) one2)
def nTheta (c s : Int) : Int := c * c + s * s
def nU (a b1 b2 b3 : Int) : Int := a * a + b1 * b1 + b2 * b2 + b3 * b3

-- Unfolding the 4 x 4 and 2 x 2 structures to their integer entries.
macro "walk_simp" : tactic => `(tactic| simp only [step, kprime, spinU, sdot, M4.mul, M4.add, M4.sc, M4.adj, M4.one,
  M4.kron, M4.mk.injEq, add2, sc2, M2.smul, M2.mul, M2.adj, M2.mk.injEq, one2, zero2, pX, pY, pZ, gi, iI, GI.ofInt,
  GI.conj, GI.add, GI.mul, GI.neg, GI.zero, GI.one, GI.mk.injEq, nTheta, nU])

-- The four blocks' sixteen entries, real and imaginary parts, each proved by `grind`.
macro "walk_close" : tactic => `(tactic|
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
    ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> grind)

theorem step_is_one_minus_iK (c s a b1 b2 b3 : Int) :
    step c s a b1 b2 b3 = M4.add (M4.sc (gi (a * c)) M4.one) (M4.sc (iI (-1)) (kprime c s a b1 b2 b3)) := by
  walk_simp; walk_close

theorem step_odd (c s a b1 b2 b3 : Int) :
    step c s (-a) (-b1) (-b2) (-b3) = M4.sc (gi (-1)) (step c s a b1 b2 b3) := by
  walk_simp; walk_close

theorem kprime_square (c s a b1 b2 b3 : Int) :
    M4.mul (kprime c s a b1 b2 b3) (kprime c s a b1 b2 b3) =
      M4.sc (gi (nTheta c s * (b1 * b1 + b2 * b2 + b3 * b3) + s * s * (a * a))) M4.one := by
  walk_simp; walk_close

theorem step_unitary (c s a b1 b2 b3 : Int) :
    M4.mul (step c s a b1 b2 b3) (step c s a b1 b2 b3).adj = M4.sc (gi (nTheta c s * nU a b1 b2 b3)) M4.one := by
  walk_simp; walk_close

theorem cayley (c s a b1 b2 b3 : Int) :
    M4.mul (M4.mul (step c s a b1 b2 b3) (step c s a b1 b2 b3))
        (M4.add (M4.sc (gi (a * c)) M4.one) (M4.sc (iI 1) (kprime c s a b1 b2 b3))) =
      M4.sc (gi (nTheta c s * nU a b1 b2 b3))
        (M4.add (M4.sc (gi (a * c)) M4.one) (M4.sc (iI (-1)) (kprime c s a b1 b2 b3))) := by
  walk_simp; walk_close

/-! ## N3. The path's Hamiltonian -/

/-- H = (Z (x) sigma).p + m X (x) 1. -/
def track (p1 p2 p3 m : Int) : M4 := M4.add (M4.kron pZ (sdot p1 p2 p3)) (M4.kron (sc2 (gi m) pX) one2)
def helicity (p1 p2 p3 : Int) : M4 := M4.kron one2 (sdot p1 p2 p3)

theorem track_square (p1 p2 p3 m : Int) :
    M4.mul (track p1 p2 p3 m) (track p1 p2 p3 m) = M4.sc (gi (p1 * p1 + p2 * p2 + p3 * p3 + m * m)) M4.one := by
  simp only [track]; walk_simp; walk_close

theorem track_keeps_helicity (p1 p2 p3 m : Int) :
    M4.mul (track p1 p2 p3 m) (helicity p1 p2 p3) = M4.mul (helicity p1 p2 p3) (track p1 p2 p3 m) := by
  simp only [track, helicity]; walk_simp; walk_close

/-- On a helicity, H = P Z + m X acting on the dock vector (x, y): (P x + m y, m x - P y). -/
def onHelicity (P m x y : Int) : Int × Int := (P * x + m * y, m * x - P * y)

theorem positive_energy_state (P m E : Int) :
    onHelicity P m (E + P) m = ((E * (E + P)) + (P * P + m * m - E * E), E * m) := by
  simp only [onHelicity, Prod.mk.injEq]; constructor <;> grind

theorem dock_weights (P m E : Int) :
    (E + P) * (E + P) * (E - P) - m * m * (E + P) = (E + P) * (E * E - P * P - m * m) := by grind

/-- Along p = (0, 0, P) the path's H keeps each spin along p-hat, and on the dock vector (x, y) it acts as P Z + m X on spin up, helicity
+1, and as -P Z + m X on spin down, helicity -1: on a helicity h it is onHelicity (h P). -/
theorem track_on_helicity (P m x y : Int) :
    (track 0 0 P m).kk.c = GI.zero ∧ (track 0 0 P m).kb.c = GI.zero ∧
    (track 0 0 P m).bk.c = GI.zero ∧ (track 0 0 P m).bb.c = GI.zero ∧
    (track 0 0 P m).kk.b = GI.zero ∧ (track 0 0 P m).kb.b = GI.zero ∧
    (track 0 0 P m).bk.b = GI.zero ∧ (track 0 0 P m).bb.b = GI.zero ∧
    (GI.add (GI.mul (track 0 0 P m).kk.a (gi x)) (GI.mul (track 0 0 P m).kb.a (gi y)),
      GI.add (GI.mul (track 0 0 P m).bk.a (gi x)) (GI.mul (track 0 0 P m).bb.a (gi y))) =
      (gi (onHelicity P m x y).1, gi (onHelicity P m x y).2) ∧
    (GI.add (GI.mul (track 0 0 P m).kk.d (gi x)) (GI.mul (track 0 0 P m).kb.d (gi y)),
      GI.add (GI.mul (track 0 0 P m).bk.d (gi x)) (GI.mul (track 0 0 P m).bb.d (gi y))) =
      (gi (onHelicity (-P) m x y).1, gi (onHelicity (-P) m x y).2) := by
  simp only [track, onHelicity]; walk_simp
  simp only [Prod.mk.injEq, GI.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> grind

/-- MAIN THEOREM. With the definitions above and no hypothesis: one hop's trace, determinant, and unitarity up to the norms; the step on a
sector is a c - i K', odd in U, unitary up to the norms, K'^2 scalar, and W^2 (a c + i K') = the norms times (a c - i K'), the Cayley
transform; the path's H squares to |p|^2 + m^2, keeps helicity, and on a helicity has the positive-energy state (E + P, m) on the shell, its
dock weights in the ratio (E + P) : (E - P), and along p-hat it is P Z + m X on each helicity. -/
theorem main :
    (∀ c s ck sk : Int, tr2 (tick c s ck sk) = gi (2 * c * ck) ∧
      (tick c s ck sk).det = gi ((c * c + s * s) * (ck * ck + sk * sk)) ∧
      M2.mul (tick c s ck sk) (tick c s ck sk).adj = sc2 (gi ((c * c + s * s) * (ck * ck + sk * sk))) one2) ∧
    (∀ c s a b1 b2 b3 : Int,
      step c s a b1 b2 b3 = M4.add (M4.sc (gi (a * c)) M4.one) (M4.sc (iI (-1)) (kprime c s a b1 b2 b3)) ∧
      step c s (-a) (-b1) (-b2) (-b3) = M4.sc (gi (-1)) (step c s a b1 b2 b3) ∧
      M4.mul (kprime c s a b1 b2 b3) (kprime c s a b1 b2 b3) =
        M4.sc (gi (nTheta c s * (b1 * b1 + b2 * b2 + b3 * b3) + s * s * (a * a))) M4.one ∧
      M4.mul (step c s a b1 b2 b3) (step c s a b1 b2 b3).adj = M4.sc (gi (nTheta c s * nU a b1 b2 b3)) M4.one ∧
      M4.mul (M4.mul (step c s a b1 b2 b3) (step c s a b1 b2 b3))
          (M4.add (M4.sc (gi (a * c)) M4.one) (M4.sc (iI 1) (kprime c s a b1 b2 b3))) =
        M4.sc (gi (nTheta c s * nU a b1 b2 b3))
          (M4.add (M4.sc (gi (a * c)) M4.one) (M4.sc (iI (-1)) (kprime c s a b1 b2 b3)))) ∧
    (∀ p1 p2 p3 m : Int,
      M4.mul (track p1 p2 p3 m) (track p1 p2 p3 m) = M4.sc (gi (p1 * p1 + p2 * p2 + p3 * p3 + m * m)) M4.one ∧
      M4.mul (track p1 p2 p3 m) (helicity p1 p2 p3) = M4.mul (helicity p1 p2 p3) (track p1 p2 p3 m)) ∧
    (∀ P m E : Int, onHelicity P m (E + P) m = ((E * (E + P)) + (P * P + m * m - E * E), E * m) ∧
      (E + P) * (E + P) * (E - P) - m * m * (E + P) = (E + P) * (E * E - P * P - m * m)) ∧
    (∀ P m x y : Int,
      (track 0 0 P m).kk.c = GI.zero ∧ (track 0 0 P m).kb.c = GI.zero ∧
      (track 0 0 P m).bk.c = GI.zero ∧ (track 0 0 P m).bb.c = GI.zero ∧
      (track 0 0 P m).kk.b = GI.zero ∧ (track 0 0 P m).kb.b = GI.zero ∧
      (track 0 0 P m).bk.b = GI.zero ∧ (track 0 0 P m).bb.b = GI.zero ∧
      (GI.add (GI.mul (track 0 0 P m).kk.a (gi x)) (GI.mul (track 0 0 P m).kb.a (gi y)),
        GI.add (GI.mul (track 0 0 P m).bk.a (gi x)) (GI.mul (track 0 0 P m).bb.a (gi y))) =
        (gi (onHelicity P m x y).1, gi (onHelicity P m x y).2) ∧
      (GI.add (GI.mul (track 0 0 P m).kk.d (gi x)) (GI.mul (track 0 0 P m).kb.d (gi y)),
        GI.add (GI.mul (track 0 0 P m).bk.d (gi x)) (GI.mul (track 0 0 P m).bb.d (gi y))) =
        (gi (onHelicity (-P) m x y).1, gi (onHelicity (-P) m x y).2)) :=
  ⟨fun c s ck sk => ⟨tick_trace c s ck sk, tick_det c s ck sk, tick_unitary c s ck sk⟩,
   fun c s a b1 b2 b3 => ⟨step_is_one_minus_iK c s a b1 b2 b3, step_odd c s a b1 b2 b3, kprime_square c s a b1 b2 b3,
     step_unitary c s a b1 b2 b3, cayley c s a b1 b2 b3⟩,
   fun p1 p2 p3 m => ⟨track_square p1 p2 p3 m, track_keeps_helicity p1 p2 p3 m⟩,
   fun P m E => ⟨positive_energy_state P m E, dock_weights P m E⟩, track_on_helicity⟩

end Walk

end ChainTheory
