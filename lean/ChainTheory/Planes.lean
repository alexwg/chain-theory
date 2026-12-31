import ChainTheory.Rules

/- ChainTheory.Planes: Part S, two measured links on any two planes of a qutrit.
   Checks Sec. S15 (Couplings, Lemma "The count names no plane"). -/

set_option autoImplicit false

namespace ChainTheory
namespace Lines

open Lean.Grind

section
variable {R : Type} [CommRing R]

/-- A turn T of the two far ends' levels and a number z on the direction off the planes. -/
def block (T : Fin 2 → Fin 2 → R) (z : R) : M3 R
  | 0, 0 => T 0 0 | 0, 1 => T 0 1 | 1, 0 => T 1 0 | 1, 1 => T 1 1 | 2, 2 => z | _, _ => 0
def low : Fin 2 → Fin 3 | 0 => 0 | 1 => 1

/-- LEMMA "The count names no plane" (i): let the planes of the two measured links be spanned by the first two directions of any two bases F
and G of the qutrit (Fc is the conjugate of F, and Gd the adjoint of G). Then for every turn T and every z, the pair ket of the copies with
the turn Fc (T + z) Gd leaves the measured qubits the matrix T, a full pair for a unitary T. -/
theorem any_two_planes (F Fc G Gd : M3 R) (hF : mul (tp F) Fc = one) (hG : mul Gd G = one) (T : Fin 2 → Fin 2 → R) (z : R) (i j : Fin 2) :
    mul (tp F) (mul (mul Fc (mul (block T z) Gd)) G) (low i) (low j) = T i j := by
  rw [mul_assoc3 Fc, ← mul_assoc3 (tp F), hF, one_mul3, mul_assoc3, hG, mul_one3]
  match i, j with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl
/-- The other way round: if the turn A of the copies, written in the two bases, leaves the qubits a full pair, it is such a turn T with a
phase off the planes. So the pair kets that do so differ by turns of the far ends and by this phase alone. -/
theorem only_these (bar : R → R) (zero : ∀ x : R, x * bar x = 0 → x = 0) (A : M3 R) (rows : ∀ i, (s3 fun k => A i k * bar (A i k)) = 1)
    (columns : ∀ j, (s3 fun k => A k j * bar (A k j)) = 1)
    (full : ∀ i : Fin 2, A (low i) 0 * bar (A (low i) 0) + A (low i) 1 * bar (A (low i) 1) = 1)
    (full' : ∀ j : Fin 2, A 0 (low j) * bar (A 0 (low j)) + A 1 (low j) * bar (A 1 (low j)) = 1) :
    A = block (fun i j => A (low i) (low j)) (A 2 2) ∧ A 2 2 * bar (A 2 2) = 1 := by
  have r0 := rows 0; have r1 := rows 1; have r2 := rows 2; have c0 := columns 0; have c1 := columns 1
  have f0 := full 0; have f1 := full 1; have g0 := full' 0; have g1 := full' 1
  simp only [s3, low] at *
  have a02 : A 0 2 = 0 := zero _ (by grind)
  have a12 : A 1 2 = 0 := zero _ (by grind)
  have a20 : A 2 0 = 0 := zero _ (by grind)
  have a21 : A 2 1 = 0 := zero _ (by grind)
  refine ⟨?_, by rw [a20, a21] at r2; grind⟩
  apply ext3
  refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> simp [block, a02, a12, a20, a21]
/-- The weight: each amplitude has a root of 1/2 from either pair and one of 1/3 from the pair ket, r with 12 r^2 = 1, so a unitary T has
the squared size 1/6. -/
theorem weight_of_a_full_pair (bar : R → R) (bm : ∀ a b, bar (a * b) = bar a * bar b) (r : R) (br : bar r = r) (hr : 12 * (r * r) = 1)
    (T : Fin 2 → Fin 2 → R) (hT : ∀ i, T i 0 * bar (T i 0) + T i 1 * bar (T i 1) = 1) :
    6 * (r * T 0 0 * bar (r * T 0 0) + r * T 0 1 * bar (r * T 0 1) + (r * T 1 0 * bar (r * T 1 0) + r * T 1 1 * bar (r * T 1 1))) = 1 := by
  have a := hT 0; have b := hT 1
  simp only [bm, br]; grind

/-- (ii): at a full qutrit whose three links stand on the three planes of a basis F, up and down of each link are the next two directions of
the basis. The site's one state epsilon then leaves the far ends all up or all down, with the one number det F, and every interchange of two
of them returns this. -/
def side (k : Fin 3) : Fin 2 → Fin 3 | 0 => k + 1 | 1 => k + 2
theorem three_full_links (F : M3 R) (s t u : Fin 2) :
    (s3 fun a => s3 fun b => s3 fun c => eps a b c * (F a (side 0 s) * F b (side 1 t) * F c (side 2 u)))
      = if s = t ∧ t = u then det F else 0 := by
  match s, t, u with
  | 0, 0, 0 | 0, 0, 1 | 0, 1, 0 | 0, 1, 1 | 1, 0, 0 | 1, 0, 1 | 1, 1, 0 | 1, 1, 1 => simp [s3, eps, side, det] <;> grind
end

/-! ## An interchange that takes a turn along -/

section
variable {K : Type} [CommRing K] {d : Nat}

/-- The interchange of the two far ends, and a turn u of the first with v of the second. -/
def exchange (g : Fin d → Fin d → K) : Fin d → Fin d → K := fun i j => g j i
def turns (u v : Fin d → Fin d → K) (g : Fin d → Fin d → K) : Fin d → Fin d → K := fun i j =>
  Rules.sum d fun p => Rules.sum d fun q => u i p * (v j q * g p q)
def still : Fin d → Fin d → K := fun i j => if i = j then 1 else 0

/-- (iii): an interchange that turns the one end by u and the other by its inverse v is the plain interchange with other names at one end,
so it has as many even and as many odd records. -/
theorem other_names (u v : Fin d → Fin d → K) (g : Fin d → Fin d → K) :
    turns u v (exchange g) = turns u still (exchange (turns v still g)) := by
  have pick : ∀ (j : Fin d) (f : Fin d → K), Rules.sum d (fun q => still j q * f q) = f j := fun j f => by
    rw [Rules.sum_one _ j]
    · simp [still]; grind
    · intro q hq; have : j ≠ q := fun e => hq e.symm
      simp [still, this]; grind
  funext i j; unfold turns exchange
  refine Rules.sum_congr fun p => ?_
  have e : Rules.sum d (fun q => u i p * (still j q * Rules.sum d fun p' => Rules.sum d fun q' => v q p' * (still p q' * g p' q')))
      = u i p * Rules.sum d fun p' => Rules.sum d fun q' => v j p' * (still p q' * g p' q') := by
    rw [Rules.sum_mul, pick j fun q => Rules.sum d fun p' => Rules.sum d fun q' => v q p' * (still p q' * g p' q')]
  rw [e, Rules.sum_mul]; congr 1; refine Rules.sum_congr fun q => ?_
  rw [Rules.sum_mul, pick p fun q' => g q q']
end

end Lines
end ChainTheory
