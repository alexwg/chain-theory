import ChainTheory.Rules

/- ChainTheory.Means: Part S, the state that a sure answer leaves: the root of the mean.
   Checks Sec. S20 (Quarks, Lemma "Root of the mean"). -/

set_option autoImplicit false

namespace ChainTheory
namespace Means

open Lean.Grind
open Rules (sum sum_mul sum_congr sum_comm)

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem square_nonneg (a : K) : 0 ≤ a * a := by
  rcases Std.le_total (a := (0 : K)) (b := a) with h | h
  · exact OrderedRing.mul_nonneg h h
  · have h' : 0 ≤ -a := by grind
    have := OrderedRing.mul_nonneg h' h'
    grind
theorem sum_nonneg : ∀ (n : Nat) (f : Fin n → K), (∀ i, 0 ≤ f i) → 0 ≤ sum n f
  | 0, _, _ => by simp only [sum]; grind
  | n + 1, f, h => by
    have a := h 0; have b := sum_nonneg n (fun i => f i.succ) fun i => h i.succ
    simp only [sum]; grind
/-- Of two numbers, the one from zero on whose square is no smaller is no smaller. -/
theorem le_of_squares (u v : K) (hu : 0 ≤ u) (h : v * v ≤ u * u) : v ≤ u := by
  rcases Std.le_total (a := v) (b := u) with q | q
  · exact q
  · have b : (v - u) * (v - u) ≤ 0 := by
      have := OrderedRing.mul_nonneg (show 0 ≤ v - u by grind) hu
      grind
    have c := square_nonneg (v - u)
    have d : (v - u) * (v - u) = 0 := by grind
    have e : v - u = 0 := by grind
    grind
/-- The Cauchy-Schwarz inequality for n numbers and n numbers. -/
theorem cauchy : ∀ (n : Nat) (a b : Fin n → K),
    sum n (fun i => a i * b i) * sum n (fun i => a i * b i) ≤ sum n (fun i => a i * a i) * sum n (fun i => b i * b i)
  | 0, _, _ => by simp only [sum]; grind
  | n + 1, a, b => by
    have ih := cauchy n (fun i => a i.succ) (fun i => b i.succ)
    have hA := sum_nonneg n (fun i => a i.succ * a i.succ) fun i => square_nonneg _
    have hB := sum_nonneg n (fun i => b i.succ * b i.succ) fun i => square_nonneg _
    simp only [sum]
    generalize sum n (fun i => a i.succ * b i.succ) = S at *
    generalize sum n (fun i => a i.succ * a i.succ) = A at *
    generalize sum n (fun i => b i.succ * b i.succ) = B at *
    generalize a 0 = x; generalize b 0 = y
    have p : 0 ≤ A * (y * y) + B * (x * x) := by
      have := OrderedRing.mul_nonneg hA (square_nonneg y); have := OrderedRing.mul_nonneg hB (square_nonneg x); grind
    have q : 2 * S * (x * y) ≤ A * (y * y) + B * (x * x) := by
      refine le_of_squares _ _ p ?_
      have r := square_nonneg (A * (y * y) - B * (x * x))
      have s := OrderedRing.mul_nonneg (show 0 ≤ A * B - S * S by grind) (square_nonneg (x * y))
      grind
    grind

/-- What an operator Q makes of a state. -/
def act {n : Nat} (Q : Fin n → Fin n → K) (f : Fin n → K) : Fin n → K := fun i => sum n fun j => Q i j * f j
def overlap {n : Nat} (f g : Fin n → K) : K := sum n fun i => f i * g i

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem overlap_act {n : Nat} (Q : Fin n → Fin n → K) (sym : ∀ i j, Q i j = Q j i) (f g : Fin n → K) :
    overlap (act Q f) g = overlap f (act Q g) := by
  unfold overlap act
  have l : ∀ i, sum n (fun j => Q i j * f j) * g i = sum n (fun j => f j * (Q j i * g i)) := fun i => by
    rw [show sum n (fun j => Q i j * f j) * g i = g i * sum n (fun j => Q i j * f j) by grind, ← sum_mul]
    exact sum_congr fun j => by rw [sym i j]; grind
  rw [sum_congr l, sum_comm]
  exact sum_congr fun j => sum_mul n (f j) fun i => Q j i * g i

/-- LEMMA "Root of the mean": let Q be a projector, its own transpose and its own square. Every state F of the norm one in which
the answer is yes, Q F = F, overlaps the state P by no more than the root of <P|Q|P>, and the state that the answer leaves, Q P
over its norm (s its undone root), by just that. The states have real entries; a state with n complex entries is one with 2 n real
ones, and the size of a complex overlap is the largest real part that a phase of F gives. -/
theorem root_of_the_mean {n : Nat} (Q : Fin n → Fin n → K) (sym : ∀ i j, Q i j = Q j i) (twice : ∀ f, act Q (act Q f) = act Q f)
    (P : Fin n → K) :
    (∀ F, act Q F = F → overlap F F = 1 → overlap F P * overlap F P ≤ overlap P (act Q P)) ∧
    ∀ s, s * s * overlap P (act Q P) = 1 →
      let F := fun i => s * act Q P i
      overlap F F = 1 ∧ act Q F = F ∧ overlap F P * overlap F P = overlap P (act Q P) := by
  have w : overlap (act Q P) (act Q P) = overlap P (act Q P) := by rw [overlap_act Q sym, twice]
  have out : ∀ (s : K) (g h : Fin n → K), overlap (fun i => s * g i) h = s * overlap g h := fun s g h => by
    unfold overlap; rw [← sum_mul]; exact sum_congr fun i => by grind
  have flip : ∀ g h : Fin n → K, overlap g h = overlap h g := fun g h => sum_congr fun i => by grind
  refine ⟨fun F yes one => ?_, fun s hs => ⟨?_, ?_, ?_⟩⟩
  · have e : overlap F P = overlap F (act Q P) := by rw [← overlap_act Q sym, yes]
    have c := cauchy n F (act Q P)
    change overlap F (act Q P) * overlap F (act Q P) ≤ overlap F F * overlap (act Q P) (act Q P) at c
    rw [one, w] at c; rw [e]; grind
  · rw [out, flip, out, w]; grind
  · funext i
    have h := congrFun (twice P) i
    unfold act at h ⊢
    rw [← h, ← sum_mul]; exact sum_congr fun j => by grind
  · rw [out, flip]; grind
end

end Means
end ChainTheory
