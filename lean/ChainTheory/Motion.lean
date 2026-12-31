import ChainTheory.Rules

/- ChainTheory.Motion: Part S, a swap of two pairs seen in motion.
   Checks the paper's Proposition "Motion through a swap" and its proof in Sec. S8 (Motion). -/

set_option autoImplicit false

namespace ChainTheory
namespace Motion

open Lean.Grind
open Rules (sum)

/-- What the proofs use of the complex numbers: i and conjugation. -/
structure Conj (R : Type) [CommRing R] where
  bar : R → R
  I : R
  II : I * I = -1
  barI : bar I = -I
  bar_one : bar 1 = 1
  bar_add : ∀ a b, bar (a + b) = bar a + bar b
  bar_mul : ∀ a b, bar (a * b) = bar a * bar b
  bar_bar : ∀ a, bar (bar a) = a

/-- Operators on a qubit, or the amplitudes of a pair of qubits, by their entries. -/
abbrev Op (R : Type) := Fin 2 → Fin 2 → R

section
variable {R : Type} [CommRing R] (C : Conj R)

def mul (A B : Op R) : Op R := fun i j => sum 2 fun k => A i k * B k j
def adj (A : Op R) : Op R := fun i j => C.bar (A j i)
def one : Op R := fun i j => if i = j then 1 else 0
def det (A : Op R) : R := A 0 0 * A 1 1 - A 0 1 * A 1 0
def tr (A : Op R) : R := A 0 0 + A 1 1
/-- The squared size of the amplitudes A. -/
def size (A : Op R) : R := sum 2 fun i => sum 2 fun j => A i j * C.bar (A i j)
/-- t + x sigma_x + y sigma_y + z sigma_z. -/
def vec (t x y z : R) : Op R
  | 0, 0 => t + z | 0, 1 => x - C.I * y | 1, 0 => x + C.I * y | 1, 1 => t - z
/-- The four outcomes of a swap at two qubits: the identity and the Pauli matrices. -/
def outcome : Fin 4 → Op R
  | 0 => vec C 1 0 0 0 | 1 => vec C 0 1 0 0 | 2 => vec C 0 0 1 0 | 3 => vec C 0 0 0 1
/-- The swap at (b, c): the amplitudes of the pairs (a, b) and (c, d), met with those of the outcome W on (b, c), leave amplitudes on (a,
d). The factor of each pair's norm, the root of one half, stands in `chance`. -/
def made (A W B : Op R) : Op R := fun a d => sum 2 fun b => sum 2 fun c => C.bar (W b c) * (A a b * B c d)

theorem two (f : Fin 2 → R) : sum 2 f = f 0 + f 1 := by
  show f 0 + (f 1 + 0) = f 0 + f 1
  generalize f 0 = x; generalize f 1 = y; grind
omit [CommRing R] in
theorem ext {A B : Op R} (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  funext i j
  match i, j with
  | 0, 0 => exact h00
  | 0, 1 => exact h01
  | 1, 0 => exact h10
  | 1, 1 => exact h11
theorem bar_zero : C.bar 0 = 0 := by
  have h := C.bar_add 0 0
  rw [show (0 : R) + 0 = 0 by grind] at h; grind
theorem bar_neg (a : R) : C.bar (-a) = - C.bar a := by
  have h := C.bar_add a (-a)
  rw [show a + -a = 0 by grind, bar_zero] at h; grind
theorem bar_sub (a b : R) : C.bar (a - b) = C.bar a - C.bar b := by
  rw [show a - b = a + -b by grind, C.bar_add, bar_neg]; grind

theorem mul_entry (A B : Op R) (i j : Fin 2) : mul A B i j = A i 0 * B 0 j + A i 1 * B 1 j := by simp only [mul, two]
theorem mul_assoc (A B D : Op R) : mul (mul A B) D = mul A (mul B D) := by
  apply ext <;> simp only [mul_entry] <;> grind
theorem adj_mul (A B : Op R) : adj C (mul A B) = mul (adj C B) (adj C A) := by
  apply ext <;> simp only [mul_entry, adj, C.bar_add, C.bar_mul] <;> grind
theorem size_eq (A : Op R) : size C A = tr (mul A (adj C A)) := by simp only [size, two, tr, mul_entry, adj]
theorem det_mul (A B : Op R) : det (mul A B) = det A * det B := by simp only [det, mul_entry]; grind

/-- The made pair is the pair seen through A W* B. -/
theorem made_eq (A W B : Op R) : made C A W B = mul (mul A fun b c => C.bar (W b c)) B := by
  apply ext <;> simp only [made, two, mul_entry] <;> grind

/-! ## The chance, the concurrence, and Einstein's sum -/

/-- The half turn of a velocity that comes with an outcome: none for the identity, and about the axis k for sigma_k. -/
def halfTurn : Fin 4 → Fin 3 → R
  | 0, _ => 1 | 1, 0 => 1 | 1, _ => -1 | 2, 1 => 1 | 2, _ => -1 | 3, 2 => 1 | 3, _ => -1
/-- An outcome turns the velocity x, y, z of the pair (c, d) by its half turn. (The outcome enters by its conjugate, which for sigma_y is
its negative.) -/
theorem outcome_turns (k : Fin 4) (t x y z : R) :
    mul (mul (fun b c => C.bar (outcome C k b c)) (vec C t x y z)) (adj C fun b c => C.bar (outcome C k b c))
      = vec C t (halfTurn k 0 * x) (halfTurn k 1 * y) (halfTurn k 2 * z) := by
  have h := C.II; have hi := C.barI; have o := C.bar_one; have z0 := bar_zero C
  have hn : C.bar (-C.I) = C.I := by rw [bar_neg, hi]; grind
  match k with
  | 0 | 1 | 2 | 3 =>
    apply ext <;> simp only [mul_entry, adj, outcome, vec, halfTurn, C.bar_add, C.bar_mul, bar_sub, hn, hi, o, z0] <;> grind
theorem outcome_unitary (k : Fin 4) :
    mul (fun b c => C.bar (outcome C k b c)) (adj C fun b c => C.bar (outcome C k b c)) = one
      ∧ mul (adj C fun b c => C.bar (outcome C k b c)) (fun b c => C.bar (outcome C k b c)) = one := by
  have h := C.II; have hi := C.barI; have o := C.bar_one; have z0 := bar_zero C
  have hn : C.bar (-C.I) = C.I := by rw [bar_neg, hi]; grind
  match k with
  | 0 | 1 | 2 | 3 =>
    constructor <;> apply ext <;>
      simp only [mul_entry, adj, outcome, vec, one, C.bar_add, C.bar_mul, bar_sub, hn, hi, o, z0] <;> simp <;> grind

theorem mul_one (A : Op R) : mul A one = A := by apply ext <;> simp only [mul_entry, one] <;> simp <;> grind
theorem tr_comm (A B : Op R) : tr (mul A B) = tr (mul B A) := by simp only [tr, mul_entry]; grind
/-- A rotation before a filter or after it leaves the squared size. -/
theorem size_right (H U : Op R) (hU : mul U (adj C U) = one) : mul (mul H U) (adj C (mul H U)) = mul H (adj C H) := by
  rw [adj_mul, mul_assoc, ← mul_assoc U, hU, ← mul_assoc, mul_one]
theorem size_left (U A : Op R) (hU : mul (adj C U) U = one) : size C (mul U A) = size C A := by
  rw [size_eq, size_eq, adj_mul, mul_assoc, tr_comm, mul_assoc, mul_assoc, hU, mul_one]
end

section
variable {R : Type} [Field R] (C : Conj R)

theorem nonzero {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by grind
/-- The chance of the outcome W: the squared size of what it leaves over those of the pairs, each amplitude with its root of one half. -/
def chance (A W B : Op R) : R := size C (made C A W B) / (2 * size C A * size C B)
/-- The square of the concurrence of the pair seen through a filter A: (2 |det A| / |A|^2)^2. -/
def concurrence2 (A : Op R) : R := 4 * (det A * C.bar (det A)) / (size C A * size C A)

/-- PROPOSITION "Motion through a swap", its second relation: for every two filters and each of the four outcomes, the chance times the
concurrence of the made pair is a quarter of the product of the concurrences. (Both sides are squared.) -/
theorem chance_concurrence (A B : Op R) (k : Fin 4) (h2 : (2 : R) ≠ 0)
    (hk : size C (made C A (outcome C k) B) ≠ 0) :
    chance C A (outcome C k) B * chance C A (outcome C k) B * concurrence2 C (made C A (outcome C k) B)
      = concurrence2 C A * concurrence2 C B / 16 := by
  have d : det (fun b c => C.bar (outcome C k b c)) * C.bar (det fun b c => C.bar (outcome C k b c)) = 1 := by
    have h := C.II; have hi := C.barI; have o := C.bar_one; have z0 := bar_zero C
    have hn : C.bar (-C.I) = C.I := by rw [bar_neg, hi]; grind
    match k with
    | 0 | 1 | 2 | 3 =>
      simp only [det, outcome, vec, C.bar_add, C.bar_mul, bar_sub, hn, hi, o, z0]; grind
  have e : det (made C A (outcome C k) B) * C.bar (det (made C A (outcome C k) B))
      = det A * C.bar (det A) * (det B * C.bar (det B)) := by
    rw [made_eq, det_mul, det_mul, C.bar_mul, C.bar_mul]
    generalize (det fun b c => C.bar (outcome C k b c)) = w at *
    generalize C.bar w = w' at *
    grind
  unfold concurrence2 chance; rw [e]
  generalize size C (made C A (outcome C k) B) = s at *
  have h16 : (16 : R) ≠ 0 := by
    have h4 := nonzero h2 h2
    have := nonzero h4 h4
    rwa [show (2 : R) * 2 * (2 * 2) = 16 by grind] at this
  grind

theorem quarter {G S w g : R} (h2 : (2 : R) ≠ 0) (hg : g ≠ 0) (hG : G ≠ 0) :
    (g * (G + S) + w + (g * (G + S) - w)) / (2 * (2 * G) * (2 * g)) = (G + S) / G / 4 := by
  have h4 := nonzero h2 h2
  rw [show (2 : R) * 2 = 4 by grind] at h4
  have := nonzero (nonzero h2 (nonzero h2 hG)) (nonzero h2 hg)
  grind
/-- A boost H = c + s.sigma takes the pair of factor g and velocity v to one of factor g (c^2 + s^2 + 2 c s.v). -/
theorem boosted (c s1 s2 s3 g v1 v2 v3 : R) (hc : c * c - (s1 * s1 + s2 * s2 + s3 * s3) = 1) :
    mul (mul (vec C c s1 s2 s3) (vec C g (g * v1) (g * v2) (g * v3))) (vec C c s1 s2 s3)
      = vec C (g * (c * c + (s1 * s1 + s2 * s2 + s3 * s3) + 2 * c * (s1 * v1 + s2 * v2 + s3 * v3)))
          (g * (2 * c * s1 + v1 + 2 * (s1 * v1 + s2 * v2 + s3 * v3) * s1))
          (g * (2 * c * s2 + v2 + 2 * (s1 * v1 + s2 * v2 + s3 * v3) * s2))
          (g * (2 * c * s3 + v3 + 2 * (s1 * v1 + s2 * v2 + s3 * v3) * s3)) := by
  have h := C.II
  apply ext <;> simp only [mul_entry, vec] <;> grind

/-- PROPOSITION "Motion through a swap", its first relation and (a). A pair (a, b) is seen through a boost H = c + s.sigma after a
rotation U, so its velocity is u = 2 c s / (c^2 + s^2) and its Lorentz factor G = c^2 + s^2. Let the pair (c, d), after the half turn that
comes with the outcome and after U, have the velocity v and the factor g. Then the outcome has the chance (1 + u.v) / 4, and the made pair
has the factor G g (1 + u.v) and Einstein's sum of u and v as its velocity w: (1 + u.v) w = u + v / G + G / (1 + G) (u.v) u. -/
theorem einstein (U B : Op R) (k : Fin 4) (c s1 s2 s3 g v1 v2 v3 : R)
    (real : C.bar c = c ∧ C.bar s1 = s1 ∧ C.bar s2 = s2 ∧ C.bar s3 = s3) (hc : c * c - (s1 * s1 + s2 * s2 + s3 * s3) = 1)
    (hU : mul U (adj C U) = one) (hU' : mul (adj C U) U = one)
    (hv : mul (mul U (mul (fun b c => C.bar (outcome C k b c)) B)) (adj C (mul U (mul (fun b c => C.bar (outcome C k b c)) B)))
      = vec C g (g * v1) (g * v2) (g * v3))
    (h2 : (2 : R) ≠ 0) (hg : g ≠ 0) (c0 : c ≠ 0) :
    let H := vec C c s1 s2 s3
    let G := c * c + (s1 * s1 + s2 * s2 + s3 * s3)
    let u1 := 2 * c * s1 / G; let u2 := 2 * c * s2 / G; let u3 := 2 * c * s3 / G
    let uv := u1 * v1 + u2 * v2 + u3 * v3
    G ≠ 0 →
      chance C (mul H U) (outcome C k) B = (1 + uv) / 4 ∧
      mul (made C (mul H U) (outcome C k) B) (adj C (made C (mul H U) (outcome C k) B))
        = vec C (G * g * (1 + uv)) (G * g * (u1 + v1 / G + G / (1 + G) * uv * u1)) (G * g * (u2 + v2 / G + G / (1 + G) * uv * u2))
            (G * g * (u3 + v3 / G + G / (1 + G) * uv * u3)) := by
  intro H G u1 u2 u3 uv hG
  obtain ⟨rc, r1, r2, r3⟩ := real
  have own : adj C H = H := by
    apply ext <;> simp only [adj, H, vec, C.bar_add, C.bar_mul, bar_sub, C.barI, rc, r1, r2, r3] <;> grind
  have m : made C (mul H U) (outcome C k) B = mul H (mul U (mul (fun b c => C.bar (outcome C k b c)) B)) := by
    rw [made_eq, mul_assoc, mul_assoc]
  have t : 1 + uv = (G + 2 * c * (s1 * v1 + s2 * v2 + s3 * v3)) / G := by grind
  have e : mul (made C (mul H U) (outcome C k) B) (adj C (made C (mul H U) (outcome C k) B))
      = mul (mul H (vec C g (g * v1) (g * v2) (g * v3))) H := by
    rw [m, adj_mul, own, mul_assoc, ← mul_assoc _ _ H, hv, ← mul_assoc]
  have hb := boosted C c s1 s2 s3 g v1 v2 v3 hc
  have g1 : 1 + G ≠ 0 := by
    rw [show 1 + G = 2 * (c * c) by grind]; exact nonzero h2 (nonzero c0 c0)
  constructor
  · have sB : size C B = 2 * g := by
      rw [← size_left C _ B (outcome_unitary C k).2, ← size_left C U _ hU', size_eq, hv]; simp only [tr, vec]; grind
    have sA : size C (mul H U) = 2 * G := by
      rw [size_eq, size_right C H U hU, own]; simp only [tr, mul_entry, H, vec]; have := C.II; grind
    unfold chance
    rw [size_eq, e, hb, sB, sA, t]; simp only [tr, vec]
    exact quarter h2 hg hG
  · rw [e, hb]; congr 1 <;> grind

/-- (b): where B is unitary, as on a link, the four outcomes have the chance 1/4 each and A A* is unchanged, whatever A is. -/
theorem at_a_link (A B : Op R) (k : Fin 4) (hB : mul B (adj C B) = one) (h2 : (2 : R) ≠ 0) (hA : size C A ≠ 0) :
    chance C A (outcome C k) B = 1 / 4 ∧
      mul (made C A (outcome C k) B) (adj C (made C A (outcome C k) B)) = mul A (adj C A) := by
  have e : mul (made C A (outcome C k) B) (adj C (made C A (outcome C k) B)) = mul A (adj C A) := by
    rw [made_eq, size_right C _ B hB, size_right C A _ (outcome_unitary C k).1]
  refine ⟨?_, e⟩
  have sB : size C B = 2 := by rw [size_eq, hB]; simp only [tr, one]; simp; grind
  unfold chance
  rw [size_eq C (made C A (outcome C k) B), e, ← size_eq, sB]
  have h4 := nonzero h2 h2
  rw [show (2 : R) * 2 = 4 by grind] at h4
  have := nonzero (nonzero h2 hA) h2
  grind

/-- The chances of the four outcomes add up to one, for every two filters. -/
theorem chances_add_up (A B : Op R) (h2 : (2 : R) ≠ 0) (hA : size C A ≠ 0) (hB : size C B ≠ 0) :
    chance C A (outcome C 0) B + chance C A (outcome C 1) B + chance C A (outcome C 2) B + chance C A (outcome C 3) B = 1 := by
  have e : size C (made C A (outcome C 0) B) + size C (made C A (outcome C 1) B) + size C (made C A (outcome C 2) B)
      + size C (made C A (outcome C 3) B) = 2 * size C A * size C B := by
    have h := C.II; have hi := C.barI; have o := C.bar_one; have z0 := bar_zero C
    have hn : C.bar (-C.I) = C.I := by rw [bar_neg, hi]; grind
    simp only [size, two, made, outcome, vec, C.bar_add, C.bar_mul, bar_sub, hn, hi, o, z0]
    grind
  unfold chance
  have := nonzero (nonzero h2 hA) hB
  grind
end

end Motion
end ChainTheory
