import ChainTheory.Algebra

/- ChainTheory.Neutrinos: Part L, the neutrinos: the ring's states and the mass matrix.
   Checks Sec. S19 (Neutrinos). -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part L. The neutrinos: CSD(3)'s rank, the ring's nine states, the matrix with its singlet state, and the phase's order -/

/-!
What this part checks, on the neutrinos' matrix, CSD(3), m_nu = Lambda [u u^T + kappa (e^(i eta) v v^T + (1/8) w w^T)], u = (0,
1, 1), v = (1, 1, 3), w = (1, 1, 0) (`w` below is another vector, the state that the first two terms leave massless):
(L1) The first two terms alone, the ring's octet states. u and v are independent, so their matrix has rank two for every kappa,
eta, and Lambda with kappa nonzero; the vector w = (2, 1, -1) is orthogonal to both, so m_nu w = 0: m_1 = 0, and the massless state, the
  first column of the mixing in the flavor basis, is (2, 1, -1)/sqrt 6, so |U_e1|^2 = 4/6 = 2/3, cos^2 theta_12 cos^2 theta_13 = 2/3 (the
  TM1 sum rule); sin^2 theta_12 = 0.318 and sin^2 theta_13 = 0.0232, the values without the singlet state, meet it within their rounding.
(L2) kappa's counts. Of a qutrit's nine displacements X^a Z^b, computed as matrices, three keep the basis (the identity and two phases,
  diagonal) and six move it; of the 729 triples of labels on a ring of three (3, 3) links, the ordered product is a multiple of the identity
  for 81 and nontrivial for 648, 8/9 of them.
(L3) eta's sign. Z X = omega X Z with omega = e^(2 pi i/3): the phase of two displacements met in either order is
  omega or its conjugate, +-2 pi/3.
(L6) The singlet state. Of the nine displacements one is a multiple of the identity, the singlet ring, and eight are not; each
  of the eight and its inverse are two, and its third power is a multiple of the identity; at a qubit every displacement, and
  at a ququart three of the fifteen, are their own inverses. With the third term the matrix's determinant is
  9 kappa^2 z/8, so m_1 m_2 m_3 = (9/8) kappa^2 Lambda^3; the electron's row gives m_beta^2 = (230/19) m_betabeta^2.
(L4) The exchange behind the scale. Of a qubit's four displacements, two (X and X Z) move a measured value to the other: an
  exchange with probability 1/2, amplitude 1/sqrt 2 per hop.
What rests on the paper: the form of the matrix, u from where a term holding the Higgs field lies, v from the measurement's routes,
the labels' composition by orientation, an interpretation that the data select, and that the uniform labels and the Born probability
give kappa (Sec. S17). What rests on standard facts: that a Hermitian rank-two form's null vector is its massless
state, and the parametrization's |U_e1| = cos theta_12 cos theta_13.
This part's main theorem depends on Part 0 alone, Part I's numbers and matrices (`QM.Cyc`, `QM.CMat`) being in the
Algebra module.
-/

namespace Neutrinos

/-! ## L1. CSD(3)'s rank and massless state -/

def u : List Int := [0, 1, 1]
def v : List Int := [1, 1, 3]
def w : List Int := [2, 1, -1]
def dotZ (a b : List Int) : Int := (List.zipWith (· * ·) a b).foldl (· + ·) 0

/-- m_nu w = Lambda [u (u.w) + kappa e^(i eta) v (v.w)], for complex Lambda kappa e^(i eta) as Gaussian integers c1, c2:
the components of c1 u (u.w) + c2 v (v.w). -/
def mW (c1 c2 : GI) : List GI :=
  List.zipWith (fun ui vi => GI.add (GI.smul (ui * dotZ u w) c1) (GI.smul (vi * dotZ v w) c2)) u v

/-! ## L2-L4. Displacements -/

/-- The shift X and the clock Z on C^d, d dividing twelve, as Part I's matrices. -/
def shiftX (d : Nat) : QM.CMat := Mat.tabulate d d (fun i j => if i = (j + 1) % d then QM.Cyc.one else QM.Cyc.zero)
def clockZ (d : Nat) : QM.CMat := Mat.tabulate d d (fun i j => if i = j then QM.Cyc.root d i else QM.Cyc.zero)
def mpow (m : QM.CMat) : Nat → QM.CMat
  | 0 => QM.ident m.length
  | n + 1 => QM.mmul m (mpow m n)
def disp (d a b : Nat) : QM.CMat := QM.mmul (mpow (shiftX d) a) (mpow (clockZ d) b)
def disps (d : Nat) : List QM.CMat := (List.range d).flatMap fun a => (List.range d).map fun b => disp d a b
/-- A multiple of the identity: off-diagonal zero and the diagonal constant. -/
def isScalar (m : QM.CMat) : Bool :=
  (List.range m.length).all fun i => (List.range m.length).all fun j =>
    if i = j then QM.get m i i == QM.get m 0 0 else QM.get m i j == QM.Cyc.zero
def isDiagonal (m : QM.CMat) : Bool :=
  (List.range m.length).all fun i => (List.range m.length).all fun j => i = j || QM.get m i j == QM.Cyc.zero
/-- The label triples on the ring whose first label is the i-th displacement, and those of them whose holonomy, the
ordered product, is a multiple of the identity. -/
def trivialFrom (i : Nat) : Nat :=
  let p := (disps 3).getD i (QM.ident 3)
  ((disps 3).flatMap fun q => (disps 3).map fun r => QM.mmul p (QM.mmul q r)).filter isScalar |>.length

/-! ## L5. The theorems -/

theorem rank_two : rank [u, v] = 2 ∧ dotZ u w = 0 ∧ dotZ v w = 0 := by decide +kernel

/-- m_nu w = 0 for every scale, kappa, and phase. -/
theorem massless (c1 c2 : GI) : mW c1 c2 = [GI.zero, GI.zero, GI.zero] := by
  obtain ⟨a1, a2⟩ := c1; obtain ⟨b1, b2⟩ := c2
  simp only [mW, u, v, w, dotZ, List.zipWith, List.foldl, GI.add, GI.smul, GI.zero, List.cons.injEq, GI.mk.injEq]
  grind

/-- |U_e1|^2 = w_e^2/|w|^2 = 2/3, and the paper's 0.318 and 0.0232 meet cos^2 cos^2 = 2/3 within their rounding:
|(682/1000)(9768/10000) - 2/3| at most the change of the product over the roundings. -/
theorem tm1 :
    3 * (w.headD 0 * w.headD 0) = 2 * dotZ w w ∧
    (let p : Int := 682 * 9768 * 3; let q : Int := 2 * 1000 * 10000
     let slack : Int := (5 * 9768 + 682 * 5) * 3
     (if p ≥ q then p - q else q - p) * 10 ≤ slack) := by decide +kernel

theorem displacements : (disps 3).length = 9 ∧ ((disps 3).filter isDiagonal).length = 3 := by decide +kernel
theorem trivial_0 : trivialFrom 0 = 9 := by decide +kernel
theorem trivial_1 : trivialFrom 1 = 9 := by decide +kernel
theorem trivial_2 : trivialFrom 2 = 9 := by decide +kernel
theorem trivial_3 : trivialFrom 3 = 9 := by decide +kernel
theorem trivial_4 : trivialFrom 4 = 9 := by decide +kernel
theorem trivial_5 : trivialFrom 5 = 9 := by decide +kernel
theorem trivial_6 : trivialFrom 6 = 9 := by decide +kernel
theorem trivial_7 : trivialFrom 7 = 9 := by decide +kernel
theorem trivial_8 : trivialFrom 8 = 9 := by decide +kernel
/-- Of the 9 x 9 x 9 = 729 label triples, 81 have a trivial holonomy and 648, 8/9 of them, a nontrivial one (the 1/9 of the outcome that
joins the ring up, which with 8/9 gives kappa, is the paper's). -/
theorem ring_classes :
    ((List.range 9).map trivialFrom).foldl (· + ·) 0 = 81 ∧ 9 * 9 * 9 - 81 = 648 ∧ 648 * 9 = 729 * 8 := by
  simp only [List.range, List.range.loop, List.map, trivial_0, trivial_1, trivial_2, trivial_3, trivial_4, trivial_5,
    trivial_6, trivial_7, trivial_8, List.foldl]; decide

theorem eta_order :
    QM.mmul (clockZ 3) (shiftX 3) = (QM.mmul (shiftX 3) (clockZ 3)).map (·.map (QM.Cyc.mul (QM.Cyc.root 3 1))) ∧
    QM.mmul (shiftX 3) (clockZ 3) = (QM.mmul (clockZ 3) (shiftX 3)).map (·.map (QM.Cyc.mul (QM.Cyc.conj (QM.Cyc.root 3 1)))) := by
  decide +kernel

theorem qubit_exchange : (disps 2).length = 4 ∧ ((disps 2).filter fun m => !isDiagonal m).length = 2 := by decide +kernel

/-! ## L6. The ring's singlet state, and the matrix with it -/

/-- A ring whose holonomy is W is a singlet ring when W is a multiple of the identity, and an octet ring otherwise. -/
def closed (m : QM.CMat) : Bool := isScalar m
/-- The displacements that are their own inverse up to a phase, among those of an octet ring. -/
def selfMirror (d : Nat) : Nat := ((disps d).filter fun m => !isScalar m && isScalar (QM.mmul m m)).length

/-- The ring's nine states: one singlet and eight octet states. An octet state and its inverse are two, four pairs of mirror images in all;
three times around brings every color back; and of the theory's dimensions the qutrit alone has no octet state that is its own mirror image
(at a qubit all three are, at a ququart three of the fifteen). -/
theorem nine_states :
    ((disps 3).filter closed).length = 1 ∧ ((disps 3).filter fun m => !closed m).length = 8 ∧
    ((List.range 3).all fun a => (List.range 3).all fun b =>
      isScalar (QM.mmul (disp 3 a b) (disp 3 ((3 - a) % 3) ((3 - b) % 3)))) = true ∧
    ((disps 3).all fun m => isScalar (QM.mmul m (QM.mmul m m))) = true ∧
    selfMirror 2 = 3 ∧ selfMirror 3 = 0 ∧ selfMirror 4 = 3 := by decide +kernel

section Matrix
open Lean.Grind
variable {R : Type} [CommRing R]
/-- Entry (i, j) of u u^T + kappa (z v v^T + t c c^T). -/
def ent (k z t ui uj vi vj ci cj : R) : R := ui * uj + k * (z * (vi * vj) + t * (ci * cj))
def det3 (a b c d e f g h i : R) : R := a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- det M = 9 kappa^2 z t, so with |z| = 1 and t = 1/8 the product of the masses is (9/8) kappa^2 Lambda^3: no neutrino is
massless. -/
theorem mass_product (k z t : R) :
    det3 (ent k z t 0 0 1 1 1 1) (ent k z t 0 1 1 1 1 1) (ent k z t 0 1 1 3 1 0)
         (ent k z t 1 0 1 1 1 1) (ent k z t 1 1 1 1 1 1) (ent k z t 1 1 1 3 1 0)
         (ent k z t 1 0 3 1 0 1) (ent k z t 1 1 3 1 0 1) (ent k z t 1 1 3 3 0 0) = 9 * (k * k * z * t) := by
  simp only [det3, ent]; grind

/-- The electron's row: kappa (z + t, z + t, 3 z). -/
theorem electron_row (k z t : R) :
    ent k z t 0 0 1 1 1 1 = k * (z + t) ∧ ent k z t 0 1 1 1 1 1 = k * (z + t) ∧ ent k z t 0 1 1 3 1 0 = k * (3 * z) := by
  simp only [ent]; grind

/-- |z + 1/8|^2 = 57/64 for a third of a turn: m_ee = (sqrt 57/8) kappa Lambda. -/
theorem electron_square (z zb t : R) (h1 : z * zb = 1) (h2 : z + zb = -1) (h3 : 8 * t = 1) :
    64 * ((z + t) * (zb + t)) = 57 := by grind
/-- The row's square is (690/64) kappa^2 Lambda^2, so m_beta^2 = (230/19) m_ee^2. -/
theorem beta_square (z zb t : R) (h1 : z * zb = 1) (h2 : z + zb = -1) (h3 : 8 * t = 1) :
    64 * ((z + t) * (zb + t) + (z + t) * (zb + t) + (3 * z) * (3 * zb)) = 690 := by grind
/-- 690/57 = 230/19, and (512/361) m_ee^4/(m_1 m_2 m_3) = kappa^2 Lambda, as whole numbers:
(57/64)^2 (512/361) = 9/8. -/
theorem ratios : 690 * 19 = 57 * 230 ∧ 57 * 57 * 512 * 8 = 9 * (64 * 64 * 361) := by decide
end Matrix

theorem main :
    (rank [u, v] = 2 ∧ dotZ u w = 0 ∧ dotZ v w = 0) ∧ (∀ c1 c2 : GI, mW c1 c2 = [GI.zero, GI.zero, GI.zero]) ∧
    ((List.range 9).map trivialFrom).foldl (· + ·) 0 = 81 ∧
    QM.mmul (clockZ 3) (shiftX 3) = (QM.mmul (shiftX 3) (clockZ 3)).map (·.map (QM.Cyc.mul (QM.Cyc.root 3 1))) ∧
    type_of% nine_states ∧ type_of% @mass_product ∧ type_of% @electron_row ∧ type_of% @electron_square ∧
    type_of% @beta_square ∧ type_of% ratios :=
  ⟨rank_two, massless, ring_classes.1, eta_order.1, nine_states, @mass_product, @electron_row, @electron_square, @beta_square,
    ratios⟩

end Neutrinos

end ChainTheory
