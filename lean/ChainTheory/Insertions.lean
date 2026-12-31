import ChainTheory.Kept
import ChainTheory.Motion

/- ChainTheory.Insertions: Part S, how many ends of the vacuum a mass term takes.
   Checks the paper's Lemma "What a count needs", Proposition "One measurement", and Corollary "Every mass". -/

set_option autoImplicit false

namespace ChainTheory
namespace Insertions

open Lean.Grind
open Motion

/-! ## Which ends a pairing needs (Lemma "What a count needs") -/

/-- An open end: a ket end or a bra end, on a level of the qubit (0 and 1) or of the qutrit (2, 3, and 4). -/
abbrev End := Bool × Fin 5
/-- How many ends of a list stand on the level l, a ket end +1 and a bra end -1. -/
def level (ends : List End) (l : Fin 5) : Int := ends.countP (fun e => e == (true, l)) - ends.countP (fun e => e == (false, l))
/-- The count of open ends at the qubits, and at the qutrits. -/
def qubits (ends : List End) : Int := level ends 0 + level ends 1
def qutrits (ends : List End) : Int := level ends 2 + level ends 3 + level ends 4

section
variable {K : Type} [CommRing K]

/-- What the phases z of the levels make of the ends: z at a ket end and its inverse z' at a bra end, one factor each. -/
def turn (z z' : Fin 5 → K) : List End → K
  | [] => 1
  | (true, l) :: es => z l * turn z z' es
  | (false, l) :: es => z' l * turn z z' es

/-- With w on the level i, its inverse on the level j, and 1 on the others, the ends turn by powers of w. -/
theorem turn_two (w w' : K) (i j : Fin 5) (hij : i ≠ j) : ∀ es : List End,
    turn (fun l => if l = i then w else if l = j then w' else 1) (fun l => if l = i then w' else if l = j then w else 1) es
      = w ^ (es.countP (fun e => e == (true, i)) + es.countP (fun e => e == (false, j)))
        * w' ^ (es.countP (fun e => e == (false, i)) + es.countP (fun e => e == (true, j)))
  | [] => by simp only [turn, List.countP_nil]; rw [Semiring.pow_zero, Semiring.pow_zero]; grind
  | (b, l) :: es => by
    have ih := turn_two w w' i j hij es
    have hji : j ≠ i := fun e => hij e.symm
    simp only [List.countP_cons]
    generalize es.countP (fun e => e == (true, i)) = p1 at *
    generalize es.countP (fun e => e == (false, j)) = p2 at *
    generalize es.countP (fun e => e == (false, i)) = m1 at *
    generalize es.countP (fun e => e == (true, j)) = m2 at *
    cases b <;> simp only [turn, ih] <;> by_cases h1 : l = i <;> by_cases h2 : l = j <;>
      simp [h1, h2, hij, hji, Kept.pow_add, Semiring.pow_succ] <;> grind

/-- LEMMA "What a count needs": let the entry f of a function of the ends, one factor for each end, stay as it is under all phases of the
five levels whose product is one. (These are changes of basis that leave a pair as it was and share one number.) If f is not zero, the
ends are complete: some whole number c gives 2 c ket ends more than bra ends at the qubits and 3 c more at the qutrits. So delta joins a
ket with a bra, epsilon joins two like ends of a qubit and three of a qutrit, and the two kinds of epsilon enter together. -/
theorem complete (dom : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0) (w w' : K) (hw : w * w' = 1) (free : ∀ m : Nat, w ^ (m + 1) ≠ 1)
    (ends : List End) (f : K)
    (same : ∀ z z' : Fin 5 → K, (∀ l, z l * z' l = 1) → z 0 * z 1 * z 2 * z 3 * z 4 = 1 → turn z z' ends * f = f) (hf : f ≠ 0) :
    ∃ c : Int, qubits ends = 2 * c ∧ qutrits ends = 3 * c := by
  have inv : ∀ m : Nat, w ^ m * w' ^ m = 1 := fun m => by rw [← Kept.mul_pow, hw, Kept.one_pow]
  have equal : ∀ p m : Nat, w ^ p * w' ^ m = 1 → p = m := fun p m h => by
    rcases Nat.lt_trichotomy p m with q | q | q
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt q
      refine absurd ?_ (free d)
      have a := inv (p + d + 1)
      rw [Nat.add_assoc, Kept.pow_add] at a h
      have b := inv p
      rw [Kept.pow_add] at h
      have c := inv (d + 1)
      grind
    · exact q
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt q
      refine absurd ?_ (free d)
      have b := inv m
      rw [Nat.add_assoc, Kept.pow_add] at h
      grind
  have two : ∀ i j : Fin 5, i ≠ j → level ends i = level ends j := fun i j hij => by
    have hji : j ≠ i := fun e => hij e.symm
    have h := same (fun l => if l = i then w else if l = j then w' else 1) (fun l => if l = i then w' else if l = j then w else 1)
      (fun l => by by_cases h1 : l = i <;> by_cases h2 : l = j <;> simp [h1, h2, hji] <;> grind)
      (by revert i j; intro i j hij hji; revert hij hji
          match i, j with
          | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => intro h; exact absurd rfl h
          | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 3, 0 | 3, 1 | 3, 2 | 3, 4
          | 4, 0 | 4, 1 | 4, 2 | 4, 3 => intro _ _; simp; grind)
    rw [turn_two w w' i j hij] at h
    have e : w ^ (ends.countP (fun e => e == (true, i)) + ends.countP (fun e => e == (false, j)))
        * w' ^ (ends.countP (fun e => e == (false, i)) + ends.countP (fun e => e == (true, j))) = 1 := by
      rcases dom (w ^ (ends.countP (fun e => e == (true, i)) + ends.countP (fun e => e == (false, j)))
        * w' ^ (ends.countP (fun e => e == (false, i)) + ends.countP (fun e => e == (true, j))) - 1) f (by grind) with q | q
      · grind
      · exact absurd q hf
    have := equal _ _ e
    unfold level; omega
  have h1 := two 1 0 (by decide); have h2 := two 2 0 (by decide); have h3 := two 3 0 (by decide); have h4 := two 4 0 (by decide)
  exact ⟨level ends 0, by unfold qubits; omega, by unfold qutrits; omega⟩
end

/-! ## The fewest insertions -/

theorem level_append (a b : List End) (l : Fin 5) : level (a ++ b) l = level a l + level b l := by
  unfold level; rw [List.countP_append, List.countP_append]; omega
/-- An end brings one unit at most, to the qubits or to the qutrits. -/
theorem net_le_length : ∀ es : List End, (qubits es).natAbs + (qutrits es).natAbs ≤ es.length
  | [] => by simp [qubits, qutrits, level]
  | (b, l) :: es => by
    have ih := net_le_length es
    unfold qubits qutrits level at *
    simp only [List.countP_cons, List.length_cons]
    match b, l with
    | true, 0 | true, 1 | true, 2 | true, 3 | true, 4 | false, 0 | false, 1 | false, 2 | false, 3 | false, 4 => simp; omega

section
variable {K : Type} [CommRing K] (dom : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0) (w w' : K) (hw : w * w' = 1)
  (free : ∀ m : Nat, w ^ (m + 1) ≠ 1) (own put : List End) (f : K)
  (same : ∀ z z' : Fin 5 → K, (∀ l, z l * z' l = 1) → z 0 * z 1 * z 2 * z 3 * z 4 = 1 → turn z z' (own ++ put) * f = f) (hf : f ≠ 0)
include dom w w' hw free same hf

/-- LEMMA "What a count needs", its order: a term with ends of its own and ends put in by the vacuum begins no earlier than at the order
of the fewest that complete it, one order for each: some c has |2 c - own at qubits| + |3 c - own at qutrits| no larger than their number. -/
theorem fewest : ∃ c : Int, (2 * c - qubits own).natAbs + (3 * c - qutrits own).natAbs ≤ put.length := by
  obtain ⟨c, h2, h3⟩ := complete dom w w' hw free (own ++ put) f same hf
  refine ⟨c, ?_⟩
  have n := net_le_length put
  unfold qubits qutrits at *
  simp only [level_append] at h2 h3
  omega
/-- PROPOSITION "One measurement", its order: the pairing of a dock with itself, two ket ends of a qubit, takes two insertions at least,
and two alone if both are bra ends of a qubit. -/
theorem second_order (hown : qubits own = 2 ∧ qutrits own = 0) : 2 ≤ put.length ∧ (put.length = 2 → qubits put = -2 ∧ qutrits put = 0) := by
  obtain ⟨c, h2, h3⟩ := complete dom w w' hw free (own ++ put) f same hf
  have n := net_le_length put
  unfold qubits qutrits at *
  simp only [level_append] at h2 h3
  omega
end

/-- A pairing that no insertions complete vanishes at every order: one end of a qutrit, whatever number of qubit ends the vacuum puts in. -/
theorem open_color {K : Type} [CommRing K] (dom : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0) (w w' : K) (hw : w * w' = 1)
    (free : ∀ m : Nat, w ^ (m + 1) ≠ 1) (l : Fin 5) (hl : 2 ≤ l.val) (put : List End) (atQubits : ∀ e ∈ put, e.2.val < 2) (f : K)
    (same : ∀ z z' : Fin 5 → K, (∀ l, z l * z' l = 1) → z 0 * z 1 * z 2 * z 3 * z 4 = 1 → turn z z' ((true, l) :: put) * f = f) : f = 0 := by
  refine Classical.byContradiction fun hf => ?_
  obtain ⟨c, -, h3⟩ := complete dom w w' hw free _ f same hf
  have none : ∀ (b : Bool) (k : Fin 5), 2 ≤ k.val → put.countP (fun e => e == (b, k)) = 0 := fun b k hk => by
    rw [List.countP_eq_zero]; intro e he h
    have := atQubits e he
    rw [beq_iff_eq] at h; rw [h] at this; simp at this; omega
  unfold qutrits level at h3
  simp only [List.countP_cons, none true 2 (by decide), none true 3 (by decide), none true 4 (by decide), none false 2 (by decide),
    none false 3 (by decide), none false 4 (by decide)] at h3
  match l, hl with
  | 2, _ | 3, _ | 4, _ => simp at h3; omega

/-! ## A body measured at one dock (Proposition "One measurement") -/

section
variable {R : Type} [CommRing R] (C : Conj R)

def flip (A : Op R) : Op R := fun i j => A j i
def op (a b c d : R) : Op R | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d
/-- epsilon, the state of two like ends of a qubit. -/
def eps : Op R := op 0 1 (-1) 0

/-- PROPOSITION "One measurement": the pairings of a dock's spinor with itself that every Lorentz transformation A, of determinant one,
keeps are the multiples of chi^T epsilon chi, the Majorana mass. -/
theorem only_majorana (B : Op R) : (∀ A : Op R, det A = 1 → mul (mul (flip A) B) A = B) ↔ ∃ b, B = fun i j => b * eps i j := by
  constructor
  · intro h
    have u := h (op 1 1 0 1) (by simp only [det, op]; grind)
    have l := h (op 1 0 1 1) (by simp only [det, op]; grind)
    have u1 := congrFun (congrFun u 0) 1; have u2 := congrFun (congrFun u 1) 1
    have l1 := congrFun (congrFun l 0) 1; have l2 := congrFun (congrFun l 0) 0
    simp only [mul_entry, flip, op] at u1 u2 l1 l2
    refine ⟨B 0 1, ext ?_ ?_ ?_ ?_⟩ <;> simp only [eps, op] <;> grind
  · rintro ⟨b, rfl⟩ A hA
    simp only [det] at hA
    apply ext <;> simp only [mul_entry, flip, eps, op] <;> grind
/-- It has no Dirac mass: no pairing of the spinor with its own conjugate is kept. -/
theorem no_dirac (h2 : ∀ x : R, 2 * x = 0 → x = 0) (B : Op R) (h : ∀ A : Op R, det A = 1 → mul (mul (adj C A) B) A = B) :
    B = fun _ _ => 0 := by
  have o := C.bar_one; have z := bar_zero C; have hi := C.barI; have II := C.II
  have u := h (op 1 1 0 1) (by simp only [det, op]; grind)
  have l := h (op 1 0 1 1) (by simp only [det, op]; grind)
  have t := h (op C.I 0 0 (-C.I)) (by simp only [det, op]; grind)
  have u1 := congrFun (congrFun u 0) 1; have u2 := congrFun (congrFun u 1) 1
  have l1 := congrFun (congrFun l 0) 1
  have t1 := congrFun (congrFun t 0) 1
  simp only [mul_entry, adj, op, o, z, hi] at u1 u2 l1 t1
  have e00 : B 0 0 = 0 := by grind
  have e11 : B 1 1 = 0 := by grind
  have e01 : B 0 1 = 0 := h2 _ (by grind)
  have e10 : B 1 0 = 0 := by grind
  exact ext e00 e01 e10 e11
end

/-! ## The masses that the condensate gives (Corollary "Every mass") -/

/-- A mass term by its weak spins, doubled, each kind that its two ends can make, and its hypercharge, with that of an insertion as the
unit. -/
structure Term where
  spins : List Nat
  y : Int
/-- a insertions and b conjugate ones, each the end of one condensate and so all alike, make the spins a / 2 and b / 2. They complete the
term if the three spins can make none and the hypercharges add up to zero. -/
def Completes (t : Term) (a b : Nat) : Prop :=
  t.y + a - b = 0 ∧ ∃ j ∈ t.spins, j ≤ a + b ∧ a ≤ j + b ∧ b ≤ j + a ∧ (j + a + b) % 2 = 0
/-- The mass term that joins two ends: of like handedness, or one of them conjugate. The hypercharges are in sixths, and an insertion has
three. -/
def pairing (s s' : Nat) (y y' : Int) : Term := ⟨if s = 1 ∧ s' = 1 then [0, 2] else [max s s'], (y + y') / 3⟩
def electron : Term := pairing 1 0 3 (-6)
def down : Term := pairing 1 0 (-1) (-2)
def up : Term := pairing 1 0 (-1) 4
def neutrino : Term := pairing 1 1 (-3) (-3)
def likeElectrons : Term := pairing 0 0 (-6) (-6)

/-- COROLLARY "Every mass": the mass of a charged fermion takes one insertion, the conjugate one for an up quark, and that of a neutrino
two; fewer complete neither. Two like singlet docks of an electron are completed at no order. -/
theorem insertions :
    (Completes electron 1 0 ∧ Completes down 1 0 ∧ Completes up 0 1 ∧ Completes neutrino 2 0) ∧
    (∀ a b, Completes electron a b ∨ Completes down a b ∨ Completes up a b → 1 ≤ a + b) ∧
    (∀ a b, Completes neutrino a b → 2 ≤ a + b) ∧ ∀ a b, ¬ Completes likeElectrons a b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Completes, electron, down, up, neutrino, pairing]
  · intro a b; simp [Completes, electron, down, up, pairing]; omega
  · intro a b; simp [Completes, neutrino, pairing]; omega
  · intro a b; simp [Completes, likeElectrons, pairing]; omega

section
variable {R : Type} [CommRing R] (C : Conj R)

/-- COROLLARY "Every mass", the W and the Z: the carriers W1, W2, W3 of the weak force and B of the hypercharge act on the insertion, the
neutral state (0, v) of a doublet, by g W.sigma + g' B, and the squared size of the result is quadratic in v. With W3 = s A + c Z and B = c
A - s Z, where g s = g' c and c^2 + s^2 = 1, the photon A drops out at every v, the W has the coupling g, and the Z one, g c + g' s, with
M_W = M_Z c. -/
theorem boson_masses (g g' v W1 W2 A Z c s : R) (real : C.bar g = g ∧ C.bar g' = g' ∧ C.bar v = v ∧ C.bar W1 = W1 ∧ C.bar W2 = W2 ∧
      C.bar A = A ∧ C.bar Z = Z ∧ C.bar c = c ∧ C.bar s = s) (angle : g * s = g' * c) (one : c * c + s * s = 1) :
    let M := vec C (g' * (c * A - s * Z)) (g * W1) (g * W2) (g * (s * A + c * Z))
    M 0 1 * v * C.bar (M 0 1 * v) + M 1 1 * v * C.bar (M 1 1 * v)
      = v * v * (g * g * (W1 * W1 + W2 * W2) + (g * c + g' * s) * (g * c + g' * s) * (Z * Z)) ∧
    (g * c + g' * s) * c = g := by
  intro M
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := real
  have h := C.II
  constructor
  · simp only [M, vec, bar_sub, C.bar_add, C.bar_mul, C.barI, r1, r2, r3, r4, r5, r6, r7, r8, r9]; grind
  · grind
/-- The Higgs boson enters as v + h, so a term in v^n couples to one boson as n times itself over v: v^n goes to v^n + n v^(n-1) h and
terms in h^2. -/
theorem one_higgs (v h : R) : ∀ n : Nat, ∃ r, (v + h) ^ (n + 1) = v ^ (n + 1) + Rules.num (n + 1) * v ^ n * h + h * h * r
  | 0 => ⟨0, by simp only [Rules.num, Semiring.pow_succ, Semiring.pow_zero]; grind⟩
  | n + 1 => by
    obtain ⟨r, hr⟩ := one_higgs v h n
    refine ⟨Rules.num (n + 1) * v ^ n + r * (v + h), ?_⟩
    rw [Semiring.pow_succ, hr, Semiring.pow_succ v (n + 1)]
    have : (Rules.num (n + 1 + 1) : R) = Rules.num (n + 1) + 1 := rfl
    rw [this, Semiring.pow_succ v n]; grind
/-- Two bosons couple to a term of two insertions as the term over v^2, and none to a charged fermion's; three couple to no mass term. -/
theorem more_higgs (v h : R) : (v + h) ^ 1 = v + h ∧ (v + h) ^ 2 = v ^ 2 + 2 * v * h + h * h := by
  constructor <;> grind
end

end Insertions
end ChainTheory
