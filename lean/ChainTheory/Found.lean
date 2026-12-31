import ChainTheory.Means

/- ChainTheory.Found: Part S, what a record fixes, what could be found beside a body, the last horizon, and light on its way.
   Checks lemmas of Secs. S6 (Histories), S17 (Mass), S27 (Gravity), and S30 (Horizons). -/

set_option autoImplicit false

namespace ChainTheory
namespace Found

open Lean.Grind
open Rules (sum sum_zero sum_mul sum_congr sum_const sum_one sum_add sum_comm num)

/-! ## Nothing recorded is lost (Lemma "Nothing recorded is lost") -/

section
variable {K : Type} [CommRing K]

/-- LEMMA "Nothing recorded is lost" (i): an outcome Q that is certain for f and impossible for g tells the two apart: they are one state
only if it is no state. -/
theorem different {n : Nat} (Q : Fin n → Fin n → K) (f g : Fin n → K) (certain : ∀ i, sum n (fun j => Q i j * f j) = f i)
    (impossible : ∀ i, sum n (fun j => Q i j * g j) = 0) (i : Fin n) (hi : f i ≠ 0) : f ≠ g := by
  intro e; rw [← e] at impossible
  exact hi (by rw [← certain i, impossible i])
/-- LEMMA "Nothing recorded is lost" (ii): let an outcome Q, its own adjoint, be certain for the state f and impossible for g. Then no
overlap is left between the two, and none after any change V that keeps all chances and so all overlaps. -/
theorem stays_different {n m : Nat} (bar : K → K) (b0 : bar 0 = 0) (Q : Fin n → Fin n → K) (f g : Fin n → K)
    (own : ∀ i j, bar (Q i j) = Q j i) (bm : ∀ a b, bar (a * b) = bar a * bar b) (ba : ∀ a b, bar (a + b) = bar a + bar b)
    (certain : ∀ i, sum n (fun j => Q i j * f j) = f i) (impossible : ∀ i, sum n (fun j => Q i j * g j) = 0)
    (V : Fin m → Fin n → K) (keeps : ∀ i j, sum m (fun x => bar (V x i) * V x j) = if i = j then 1 else 0) :
    sum n (fun i => bar (f i) * g i) = 0 ∧
      sum m (fun x => bar (sum n fun i => V x i * f i) * sum n fun j => V x j * g j) = 0 := by
  have bs : ∀ (k : Nat) (h : Fin k → K), bar (sum k h) = sum k fun i => bar (h i) := fun k => by
    induction k with
    | zero => intro h; exact b0
    | succ k ih => intro h; simp only [sum]; rw [ba, ih]
  have a : sum n (fun i => bar (f i) * g i) = 0 := by
    have e : ∀ i, bar (f i) * g i = sum n fun j => bar (f j) * (Q j i * g i) := fun i => by
      rw [← certain i, bs, show sum n (fun j => bar (Q i j * f j)) * g i = g i * sum n fun j => bar (Q i j * f j) by grind, ← sum_mul]
      refine sum_congr fun j => ?_
      rw [bm, own]; grind
    rw [sum_congr e, sum_comm]
    refine (sum_congr fun j => ?_).trans (sum_zero n)
    rw [sum_mul, impossible]; grind
  refine ⟨a, ?_⟩
  have e : ∀ x, bar (sum n fun i => V x i * f i) * sum n (fun j => V x j * g j)
      = sum n fun i => sum n fun j => bar (f i) * g j * (bar (V x i) * V x j) := fun x => by
    rw [bs, show ∀ p q : K, p * q = q * p by grind, ← sum_mul]
    refine sum_congr fun i => ?_
    rw [show ∀ p q : K, p * q = q * p by grind, ← sum_mul]
    exact sum_congr fun j => by rw [bm]; grind
  rw [sum_congr e, sum_comm, ← a]
  refine sum_congr fun i => ?_
  rw [sum_comm, sum_one _ i]
  · rw [sum_mul, keeps]; simp; grind
  · intro j hj; have : i ≠ j := fun e => hj e.symm
    rw [sum_mul, keeps]; simp [this]; grind

/-- (iv): an operator X on a part of d levels and the rest, of m + 1 levels, does not move the state of the part if its trace over the
rest is zero. All entries but the d^2 at the rest's first level can be chosen at will, and they fix these, so D^2 - d^2 directions are
left, with D = d (m + 1) levels in all. -/
theorem directions_left {d m : Nat} (Y : Fin d → Fin (m + 1) → Fin d → Fin (m + 1) → K) :
    ∃ X : Fin d → Fin (m + 1) → Fin d → Fin (m + 1) → K,
      ((∀ i j, sum (m + 1) (fun s => X i s j s) = 0) ∧ ∀ i s j t, ¬(s = 0 ∧ t = 0) → X i s j t = Y i s j t) ∧
      ∀ X', ((∀ i j, sum (m + 1) (fun s => X' i s j s) = 0) ∧ ∀ i s j t, ¬(s = 0 ∧ t = 0) → X' i s j t = Y i s j t) → X' = X := by
  refine ⟨fun i s j t => if s = 0 ∧ t = 0 then - sum m (fun u => Y i u.succ j u.succ) else Y i s j t, ⟨fun i j => ?_, fun i s j t h => ?_⟩, ?_⟩
  · simp only [sum]; simp [Fin.succ_ne_zero]; grind
  · simp [h]
  · rintro X' ⟨tr, same⟩
    funext i s j t
    by_cases h : s = 0 ∧ t = 0
    · simp only [h, and_self, ite_true]
      have e := tr i j
      simp only [sum] at e
      rw [sum_congr fun u : Fin m => same i u.succ j u.succ fun h => Fin.succ_ne_zero u h.1] at e
      grind
    · simp only [h, ite_false]; exact same i s j t h
/-- The numbers for a mass, whose unit has 36^3 operators and holds two qubits, and for an off-diagonal entry between two generations, which
holds three. -/
theorem directions_of_a_mass : (216 * 216 = 36 ^ 3 ∧ 4 * 54 = 216 ∧ 216 ^ 2 - 4 ^ 2 = 46640) ∧ 8 * 27 = 216 ∧ 216 ^ 2 - 8 ^ 2 = 46592 := by
  decide +kernel
end

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- (iii): chances are from zero on, so if their sum over the ways of a count is zero, each of these ways has none. A way that has another
outcome than the one that is fixed is therefore not among them. -/
theorem no_other_outcome : ∀ (n : Nat) (p : Fin n → K), (∀ i, 0 ≤ p i) → sum n p = 0 → ∀ i, p i = 0
  | 0, _, _, _ => fun i => i.elim0
  | n + 1, p, h, z => by
    have a := h 0; have b := Means.sum_nonneg n (fun i => p i.succ) fun i => h i.succ
    simp only [sum] at z
    have ih := no_other_outcome n (fun i => p i.succ) (fun i => h i.succ) (by grind)
    intro i
    induction i using Fin.cases with
    | zero => grind
    | succ i => exact ih i

/-! ## What could be found beside a body (Lemmas "Found whole" and "What a count leaves out") -/

/-- LEMMA "Found whole" (i): let a body of the mass m at rest be found as a body of the mass m, of energy e, and something beside it, of
the mass k and energy l. The two have opposite momenta of the square q. Then what is beside it has no mass, no energy, and no momentum: it
is light alone, at the end of its spectrum. -/
theorem light_alone (m k e l q : K) (hq : 0 ≤ q) (he : 0 ≤ e) (hl : 0 ≤ l) (body : e * e = m * m + q)
    (other : l * l = k * k + q) (rest : e + l = m) : k = 0 ∧ l = 0 ∧ q = 0 := by
  have a : m ≤ e := Means.le_of_squares e m he (by grind)
  have l0 : l = 0 := by grind
  have kk := Means.square_nonneg k
  have z : k * k = 0 := by rw [l0] at other; grind
  exact ⟨by grind, l0, by rw [l0] at other; grind⟩
/-- Beside light, at k^2 = 0, no pair can be found: two bodies of the mass m have a total energy E and momentum P with E^2 - P^2 at least
(2 m)^2. -/
theorem nothing_beside_light (m e l : K) (p q : Fin 3 → K) (he : 0 ≤ e) (hl : 0 ≤ l) (one : e * e = m * m + sum 3 fun a => p a * p a)
    (two : l * l = m * m + sum 3 fun a => q a * q a) :
    (2 * m) * (2 * m) ≤ (e + l) * (e + l) - sum 3 fun a => (p a + q a) * (p a + q a) := by
  have c := Means.cauchy 4 (Fin.cases (motive := fun _ => K) m p) (Fin.cases (motive := fun _ => K) m q)
  have s4 : ∀ f : Fin 4 → K, sum 4 f = f 0 + sum 3 fun i => f i.succ := fun f => rfl
  simp only [s4, Fin.cases_zero, Fin.cases_succ] at c
  rw [← one, ← two] at c
  have b := Means.le_of_squares (e * l) _ (OrderedRing.mul_nonneg he hl) (Std.le_trans c (by grind))
  have x : sum 3 (fun a => (p a + q a) * (p a + q a)) = sum 3 (fun a => p a * p a) + sum 3 (fun a => q a * q a) + 2 * sum 3 fun a => p a * q a := by
    rw [← sum_mul, ← sum_add, ← sum_add]; exact sum_congr fun a => by grind
  rw [x]; grind

/-! ## The last horizon (Lemma "Zero is a value") -/

/-- LEMMA "Zero is a value" (i): in a space of the curvature L alone, a sphere of the radius r stands at rest around an observer where 1 -
L r^2 / 3 is from zero on. For L above zero its area, 4 pi r^2, is 12 pi / L at most, that of the final horizon, and there it is just that
(`edge`). For L zero or below, areas have no end. -/
theorem areas (L : K) : (0 < L → ∀ r, 0 ≤ 1 - L * (r * r) / 3 → 4 * (r * r) ≤ 12 / L) ∧
    (L ≤ 0 → ∀ A, ∃ r, 0 ≤ 1 - L * (r * r) / 3 ∧ A ≤ 4 * (r * r)) := by
  have one : (0 : K) < 1 := OrderedRing.zero_lt_one
  have t : ∀ x : K, x / 3 * 3 = x := fun x => by grind
  constructor
  · intro hL r h
    have i := (Field.IsOrdered.inv_pos_iff (a := L)).mpr hL
    have li : L * L⁻¹ = 1 := Field.mul_inv_cancel (by grind)
    have a : 0 ≤ 3 - L * (r * r) := by have := t (L * (r * r)); grind
    have b := OrderedRing.mul_nonneg a (show 0 ≤ L⁻¹ by grind)
    rw [show (3 - L * (r * r)) * L⁻¹ = 3 * L⁻¹ - r * r * (L * L⁻¹) by grind, li] at b
    rw [Field.div_eq_mul_inv]; grind
  · intro hL A
    have grow : ∀ r : K, 0 ≤ 1 - L * (r * r) / 3 := fun r => by
      have a := OrderedRing.mul_nonneg (show 0 ≤ -L by grind) (Means.square_nonneg r)
      have := t (L * (r * r)); grind
    rcases Std.le_total (a := A) (b := 1) with h | h
    · exact ⟨1, grow 1, by grind⟩
    · refine ⟨A, grow A, ?_⟩
      have := OrderedRing.mul_nonneg (show 0 ≤ A - 1 by grind) (show 0 ≤ A by grind)
      grind
theorem edge (L r : K) (hL : 0 < L) (h : 1 - L * (r * r) / 3 = 0) : 4 * (r * r) = 12 / L := by
  have : L ≠ 0 := by grind
  grind
/-- Beside (ii): horizons of one to M pairs have 2^(M + 1) - 2 ways together, for a large M one bit more than M pairs hold. So a mean over
the sizes would hold a bit that no pair holds. -/
theorem ways_of_all_sizes : ∀ M : Nat, ((List.range M).map fun k => 2 ^ (k + 1)).sum + 2 = 2 ^ (M + 1)
  | 0 => rfl
  | M + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append]
    have := ways_of_all_sizes M
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [Nat.pow_succ 2 (M + 1)]; omega

/-! ## Light on its way (Lemmas "One crossing, one passage" and "Light that is recorded once") -/

/-- LEMMA "Light that is recorded once" (i): let one part of the way after another be asked, each with a no kept, and let the part j find
the light with a / (1 - a j) after j times no. Then every part finds it with the same chance a, and no part of n with 1 - a n. -/
def unfound (a : K) : Nat → K
  | 0 => 1
  | n + 1 => unfound a n * (1 - a / (1 - a * num n))
theorem recorded_once (a : K) : ∀ n : Nat, (∀ j, j < n → 1 - a * num j ≠ 0) → unfound a n = 1 - a * num n
  | 0, _ => by simp only [unfound, num]; grind
  | n + 1, h => by
    have ih := recorded_once a n fun j hj => h j (by omega)
    have := h n (by omega)
    simp only [unfound, num]; rw [ih]; grind
theorem each_part_alike (a : K) (n : Nat) (h : ∀ j, j ≤ n → 1 - a * num j ≠ 0) : unfound a n * (a / (1 - a * num n)) = a := by
  rw [recorded_once a n fun j hj => h j (by omega)]; have := h n (by omega); grind
/-- These are chances as long as a n is one at most, and no longer: the parts and the none add up to one, and none has a chance from zero
on just then. -/
theorem all_the_outcomes (a : K) (n : Nat) : sum n (fun _ => a) + (1 - a * num n) = 1 ∧ (0 ≤ 1 - a * num n ↔ a * num n ≤ 1) := by
  rw [sum_const]; constructor
  · grind
  · constructor <;> intro h <;> grind
/-- With the chance a after each no instead, the parts would not be alike: the second would find the light with a (1 - a). -/
theorem not_a_each_time (a : K) (h0 : a ≠ 0) : a * (1 - a) ≠ a := by
  intro h
  have : a * a = 0 := by grind
  exact h0 (by grind)
end

section
variable {K : Type} [Field K]

/-- (ii): one state of n waves, each with the amplitude r of its share, a / n, has the chance a n, that of n finds apart. -/
theorem one_state_of_waves (a r : K) (n : Nat) (hr : num n * (r * r) = a) : sum n (fun _ => r) * sum n (fun _ => r) = a * num n := by
  rw [sum_const, ← hr]; grind

/-- LEMMAS "One crossing, one passage" and "Light that is recorded once" (iii): let the passages f on a way from x to y go by y / x alone,
and let those of two stretches add. Then they go as a logarithm: those of a product add, and n equal steps bring n times one step. -/
theorem as_a_logarithm (f : K → K → K) (alone : ∀ c x y, c ≠ 0 → x ≠ 0 → y ≠ 0 → f (c * x) (c * y) = f x y)
    (add : ∀ x y z, x ≠ 0 → y ≠ 0 → z ≠ 0 → f x y + f y z = f x z) :
    (∀ a b, a ≠ 0 → b ≠ 0 → f 1 (a * b) = f 1 a + f 1 b) ∧ ∀ a : K, a ≠ 0 → ∀ n : Nat, f 1 (a ^ n) = num n * f 1 a := by
  have p : ∀ a b, a ≠ 0 → b ≠ 0 → f 1 (a * b) = f 1 a + f 1 b := fun a b ha hb => by
    have one : (1 : K) ≠ 0 := fun e => ha (by rw [show a = a * 1 by grind, e]; grind)
    rw [← add 1 a (a * b) one ha (by grind), ← alone a 1 b ha one hb, show a * 1 = a by grind]
  refine ⟨p, fun a ha n => ?_⟩
  induction n with
  | zero =>
    have one : (1 : K) ≠ 0 := fun e => ha (by rw [show a = a * 1 by grind, e]; grind)
    have := p 1 1 one one
    rw [Semiring.pow_zero]; simp only [num]
    rw [show (1 : K) * 1 = 1 by grind] at this; grind
  | succ n ih =>
    rw [Semiring.pow_succ, p _ _ (fun h => ha (Field.of_pow_eq_zero a n h)) ha, ih]; simp only [num]; grind
/-- On the way to the final horizon, light's own step and that of space make each passage: from the radius r0, with x = H r0, they grow it
by (1 + x) / 2 x and by 2 / (1 + x), whose product is 1 / x, all of the way to the crossing at 1 / H. So the passages are those of 1 / x,
however fast space grows. -/
theorem to_the_crossing (f : K → K → K) (alone : ∀ c x y, c ≠ 0 → x ≠ 0 → y ≠ 0 → f (c * x) (c * y) = f x y)
    (add : ∀ x y z, x ≠ 0 → y ≠ 0 → z ≠ 0 → f x y + f y z = f x z) (x : K) (h2 : (2 : K) ≠ 0) (hx : x ≠ 0) (hx1 : 1 + x ≠ 0) :
    f 1 ((1 + x) / (2 * x)) + f 1 (2 / (1 + x)) = f 1 (1 / x) := by
  rw [← (as_a_logarithm f alone add).1 _ _ (by grind) (by grind)]; congr 1; grind
end

/-- LEMMA "What a count leaves out" (ii): of the carriers by the links on which they lie, a photon (2, 3), a W or a Z (2, 4), the Higgs
boson (4, 4), and a gluon (3, 3), a measurement, which fixes d1 d2 of six at most, can fix that of light alone. -/
def carriers : List (String × Nat × Nat) := [("photon", 2, 3), ("W and Z", 2, 4), ("Higgs", 4, 4), ("gluon", 3, 3)]
theorem light_can_be_fixed : (carriers.filter fun c => c.2.1 * c.2.2 ≤ 6).map (·.1) = ["photon"] := by decide +kernel

end Found
end ChainTheory
