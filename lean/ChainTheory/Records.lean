import ChainTheory.Means

/- ChainTheory.Records: Part S, records: the one map that averages over all that no record fixes.
   Checks the paper's Theorem "Records" and its proof in Sec. S4 (Measurement). -/

set_option autoImplicit false

namespace ChainTheory
namespace Records

open Lean.Grind

/-- Operators with an adjoint, the real numbers and i among them, and a trace, or rather its real part. The matrices on the states of a
configuration are of this kind, at every dimension. -/
structure Operators (A K : Type) [Ring A] [Field K] [LE K] where
  star : A → A
  real : K → A
  i : A
  tr : A → K
  star_add : ∀ a b, star (a + b) = star a + star b
  star_mul : ∀ a b, star (a * b) = star b * star a
  star_star : ∀ a, star (star a) = a
  star_real : ∀ t, star (real t) = real t
  star_i : star i = -i
  real_add : ∀ s t, real (s + t) = real s + real t
  real_mul : ∀ s t, real (s * t) = real s * real t
  real_one : real 1 = 1
  real_comm : ∀ t a, a * real t = real t * a
  i_comm : ∀ a, a * i = i * a
  i_i : i * i = -1
  tr_add : ∀ a b, tr (a + b) = tr a + tr b
  tr_comm : ∀ a b, tr (a * b) = tr (b * a)
  tr_real : ∀ t a, tr (real t * a) = t * tr a
  tr_star : ∀ a, tr (star a) = tr a
  pos : ∀ a, 0 ≤ tr (star a * a)

section
variable {A K : Type} [Ring A] [Field K] [LE K] (O : Operators A K)

/-- F is a positive linear map onto N that leaves every element of N unchanged and keeps the trace. -/
structure Predicts (N : A → Prop) (F : A → A) : Prop where
  add : ∀ a b, F (a + b) = F a + F b
  real : ∀ t a, F (O.real t * a) = O.real t * F a
  i : ∀ a, F (O.i * a) = O.i * F a
  self : ∀ a, O.star (F (O.star a * a)) = F (O.star a * a)
  positive : ∀ a b, 0 ≤ O.tr (O.star b * F (O.star a * a) * b)
  onto : ∀ a, N (F a)
  fixed : ∀ a, N a → F a = a
  trace : ∀ a, O.tr (F a) = O.tr a

/-- N is an algebra of records: it contains the identity and differences, and its projectors tell its elements apart, since they generate
it. -/
structure Algebra (N : A → Prop) : Prop where
  one : N 1
  sub : ∀ a b, N a → N b → N (a - b)
  generated : ∀ a, N a → O.star a = a → (∀ q, N q → q * q = q → O.star q = q → O.tr (a * q) = 0) → a = 0

namespace Operators
theorem tr_zero : O.tr 0 = 0 := by
  have h := O.tr_add 0 0
  rw [show (0 : A) + 0 = 0 by grind] at h; grind
theorem tr_neg (a : A) : O.tr (-a) = - O.tr a := by
  have h := O.tr_add a (-a)
  rw [show a + -a = 0 by grind, O.tr_zero] at h; grind
theorem tr_sub (a b : A) : O.tr (a - b) = O.tr a - O.tr b := by
  rw [show a - b = a + -b by grind, O.tr_add, O.tr_neg]; grind
theorem star_zero : O.star 0 = 0 := by
  have h := O.star_add 0 0
  rw [show (0 : A) + 0 = 0 by grind] at h; grind
theorem star_neg (a : A) : O.star (-a) = - O.star a := by
  have h := O.star_add a (-a)
  rw [show a + -a = 0 by grind, O.star_zero] at h; grind
theorem star_sub (a b : A) : O.star (a - b) = O.star a - O.star b := by
  rw [show a - b = a + -b by grind, O.star_add, O.star_neg]; grind
theorem star_one : O.star 1 = 1 := by rw [← O.real_one, O.star_real]
theorem real_zero : O.real 0 = 0 := by
  have h := O.real_add 0 0
  rw [show (0 : K) + 0 = 0 by grind] at h; grind
end Operators

variable [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-- What stays from zero on for every t has no part that goes with t. -/
theorem no_slope (u v : K) (h : ∀ t : K, 0 ≤ u + t * v) : v = 0 := by
  by_cases e : v = 0
  · exact e
  · have q := h (-(u + 1) * v⁻¹)
    have c : v * v⁻¹ = 1 := Field.mul_inv_cancel e
    have : u + -(u + 1) * v⁻¹ * v = -1 := by grind
    rw [this] at q
    have : (0 : K) < 1 := OrderedRing.zero_lt_one
    grind

variable {O} {N : A → Prop} {F G : A → A}

/-- Where one record shuts out another, p q = 0, the part of an observable that p takes part in has no weight at q. -/
theorem no_cross (hF : Predicts O N F) (p q h : A) (hp : N p) (pp : p * p = p) (ps : O.star p = p)
    (qq : q * q = q) (qs : O.star q = q) (pq : p * q = 0) (hs : O.star h = h) : O.tr (F (h * p + p * h) * q) = 0 := by
  refine no_slope (O.tr (F (h * h) * q)) _ fun t => ?_
  have pos := hF.positive (h + O.real t * p) q
  have e : O.star (h + O.real t * p) * (h + O.real t * p)
      = h * h + (O.real t * (h * p + p * h) + O.real (t * t) * p) := by
    rw [O.star_add, O.star_mul, hs, ps, O.star_real, O.real_comm, O.real_mul]
    have c : h * (O.real t * p) = O.real t * (h * p) := by rw [← Semiring.mul_assoc, O.real_comm, Semiring.mul_assoc]
    have d : O.real t * p * (O.real t * p) = O.real t * O.real t * p := by
      rw [Semiring.mul_assoc, ← Semiring.mul_assoc p, O.real_comm, Semiring.mul_assoc, pp, ← Semiring.mul_assoc]
    have r : (h + O.real t * p) * (h + O.real t * p)
        = h * h + h * (O.real t * p) + O.real t * (p * h) + O.real t * p * (O.real t * p) := by grind
    rw [r, c, d]; grind
  rw [e, hF.add, hF.add, hF.real, hF.real, hF.fixed p hp, qs] at pos
  have z : O.tr (q * (F (h * h) + (O.real t * F (h * p + p * h) + O.real (t * t) * p)) * q)
      = O.tr (F (h * h) * q) + t * O.tr (F (h * p + p * h) * q) := by
    rw [Semiring.mul_assoc, O.tr_comm, Semiring.mul_assoc, qq]
    have r : (F (h * h) + (O.real t * F (h * p + p * h) + O.real (t * t) * p)) * q
        = F (h * h) * q + (O.real t * (F (h * p + p * h) * q) + O.real (t * t) * (p * q)) := by grind
    rw [r, O.tr_add, O.tr_add, O.tr_real, O.tr_real, pq, O.tr_zero]; grind
  rw [z] at pos; exact pos

theorem no_corner (hF : Predicts O N F) (p q h : A) (hp : N p) (pp : p * p = p) (ps : O.star p = p)
    (qq : q * q = q) (qs : O.star q = q) (pq : p * q = 0) (hs : O.star h = h) : O.tr (F (p * h * p) * q) = 0 := by
  have a := no_cross hF p q h hp pp ps qq qs pq hs
  have b := no_cross hF p q (h * p + p * h) hp pp ps qq qs pq (by rw [O.star_add, O.star_mul, O.star_mul, hs, ps]; grind)
  have e : (h * p + p * h) * p + p * (h * p + p * h) = (h * p + p * h) + (p * h * p + p * h * p) := by
    have r : (h * p + p * h) * p + p * (h * p + p * h) = h * (p * p) + (p * h * p + p * h * p) + (p * p) * h := by grind
    rw [r, pp]; grind
  rw [e, hF.add (h * p + p * h), hF.add (p * h * p)] at b
  have r : (F (h * p + p * h) + (F (p * h * p) + F (p * h * p))) * q
      = F (h * p + p * h) * q + (F (p * h * p) * q + F (p * h * p) * q) := by grind
  rw [r, O.tr_add, O.tr_add, a] at b
  grind

/-- At every record q, the map gives an observable the chance-weighted value that it has: tr(F(h) q) = tr(h q). -/
theorem weight (hN : Algebra O N) (hF : Predicts O N F) (q h : A) (hq : N q) (qq : q * q = q) (qs : O.star q = q)
    (hs : O.star h = h) : O.tr (F h * q) = O.tr (h * q) := by
  have hp : N (1 - q) := hN.sub 1 q hN.one hq
  have pp : (1 - q) * (1 - q) = 1 - q := by
    have : (1 - q) * (1 - q) = 1 - q - q + q * q := by grind
    rw [this, qq]; grind
  have ps : O.star (1 - q) = 1 - q := by rw [O.star_sub, O.star_one, qs]
  have pq : (1 - q) * q = 0 := by
    have : (1 - q) * q = q - q * q := by grind
    rw [this, qq]; grind
  have qp : q * (1 - q) = 0 := by
    have : q * (1 - q) = q - q * q := by grind
    rw [this, qq]; grind
  have a := no_cross hF (1 - q) q h hp pp ps qq qs pq hs
  have b := no_corner hF (1 - q) q h hp pp ps qq qs pq hs
  have c := no_corner hF q (1 - q) h hq qq qs pp ps qp hs
  have e : h + (1 - q) * h * (1 - q) = q * h * q + (h * (1 - q) + (1 - q) * h) := by grind
  have s := congrArg (fun x => O.tr (F x * q)) e
  simp only [hF.add h, hF.add (q * h * q)] at s
  rw [Semiring.right_distrib, Semiring.right_distrib, O.tr_add, O.tr_add, a, b] at s
  have w : O.tr (F (q * h * q) * q) + O.tr (F (q * h * q) * (1 - q)) = O.tr (q * h * q) := by
    rw [← O.tr_add, ← hF.trace (q * h * q)]; congr 1; grind
  rw [c] at w
  have v : O.tr (q * h * q) = O.tr (h * q) := by rw [Semiring.mul_assoc, O.tr_comm, Semiring.mul_assoc, qq]
  grind

/-- A positive map takes an observable to an observable. -/
theorem self (hF : Predicts O N F) (h : A) (hs : O.star h = h) : O.star (F h) = F h := by
  have a := hF.self (1 + h)
  have b := hF.self (1 - h)
  rw [O.star_add, O.star_one, hs] at a
  rw [O.star_sub, O.star_one, hs] at b
  have e : (1 + h) * (1 + h) = (1 - h) * (1 - h) + O.real 4 * h := by
    have : O.real 4 = 1 + 1 + 1 + 1 := by
      rw [show (4 : K) = 1 + 1 + 1 + 1 by grind]; simp only [O.real_add, O.real_one]
    rw [this]; grind
  rw [e, hF.add, O.star_add, b, hF.real, O.star_mul, O.star_real, O.real_comm] at a
  have q : O.real 4 * O.star (F h) = O.real 4 * F h := by grind
  have u : O.real (4 : K)⁻¹ * O.real 4 = 1 := by
    rw [← O.real_mul, ← O.real_one]; congr 1; grind
  have := congrArg (O.real (4 : K)⁻¹ * ·) q
  simp only [← Semiring.mul_assoc, u] at this
  grind

/-- Two linear maps that agree on the observables agree on every operator. -/
theorem on_observables {F G : A → A} (hF : ∀ a b, F (a + b) = F a + F b) (hG : ∀ a b, G (a + b) = G a + G b)
    (rF : ∀ t a, F (O.real t * a) = O.real t * F a) (rG : ∀ t a, G (O.real t * a) = O.real t * G a)
    (iF : ∀ a, F (O.i * a) = O.i * F a) (iG : ∀ a, G (O.i * a) = O.i * G a)
    (obs : ∀ h, O.star h = h → F h = G h) (a : A) : F a = G a := by
  have x := obs (a + O.star a) (by rw [O.star_add, O.star_star]; grind)
  have y := obs (O.i * (a - O.star a)) (by
    rw [O.star_mul, O.star_sub, O.star_star, O.star_i]
    have : (O.star a - a) * -O.i = (a - O.star a) * O.i := by grind
    rw [this, O.i_comm])
  rw [iF, iG] at y
  have y : F (a - O.star a) = G (a - O.star a) := by
    have := congrArg (-O.i * ·) y
    simp only [← Semiring.mul_assoc] at this
    rwa [show -O.i * O.i = 1 by rw [show -O.i * O.i = -(O.i * O.i) by grind, O.i_i]; grind, Semiring.one_mul, Semiring.one_mul] at this
  have two : O.real 2 * a = (a + O.star a) + (a - O.star a) := by
    rw [show (2 : K) = 1 + 1 by grind, O.real_add, O.real_one]; grind
  have t : O.real 2 * F a = O.real 2 * G a := by rw [← rF, ← rG, two, hF, hG, x, y]
  have u : O.real (2 : K)⁻¹ * O.real 2 = 1 := by
    rw [← O.real_mul, ← O.real_one]; congr 1; grind
  have := congrArg (O.real (2 : K)⁻¹ * ·) t
  simp only [← Semiring.mul_assoc, u] at this
  grind

/-- THEOREM "Records": there is at most one positive linear map onto the algebra N of the records that leaves every element of N unchanged
and keeps the trace. -/
theorem only_one (hN : Algebra O N) (hF : Predicts O N F) (hG : Predicts O N G) (a : A) : F a = G a :=
  on_observables hF.add hG.add hF.real hG.real hF.i hG.i (fun h hs => by
    have z := hN.generated (F h - G h) (hN.sub _ _ (hF.onto h) (hG.onto h))
      (by rw [O.star_sub, self hF h hs, self hG h hs]) fun q hq qq qs => by
        have r : (F h - G h) * q = F h * q - G h * q := by grind
        rw [r, O.tr_sub, weight hN hF q h hq qq qs hs, weight hN hG q h hq qq qs hs]; grind
    grind) a

/-- The mean over all that a smaller algebra M of records leaves open takes in the mean over what a larger one, N, leaves open. -/
theorem tower {M : A → Prop} (hM : Algebra O M) (hN : Algebra O N) (inside : ∀ a, M a → N a) (hF : Predicts O N F)
    (hG : Predicts O M G) (a : A) : G (F a) = G a :=
  on_observables (F := fun a => G (F a)) (fun a b => by rw [hF.add, hG.add]) hG.add (fun t a => by rw [hF.real, hG.real]) hG.real
    (fun a => by rw [hF.i, hG.i]) hG.i (fun h hs => by
      have s := self hF h hs
      have z := hM.generated (G (F h) - G h) (hM.sub _ _ (hG.onto _) (hG.onto h))
        (by rw [O.star_sub, self hG _ s, self hG h hs]) fun q hq qq qs => by
          have r : (G (F h) - G h) * q = G (F h) * q - G h * q := by grind
          rw [r, O.tr_sub, weight hM hG q _ hq qq qs s, weight hM hG q h hq qq qs hs, weight hN hF q h (inside q hq) qq qs hs]
          grind
      grind) a

end

/-! ## The map itself, for the outcomes of a complete measurement -/

section
variable {A : Type} [Ring A]

/-- A sum of operators. -/
def total : (n : Nat) → (Fin n → A) → A
  | 0, _ => 0
  | n + 1, f => f 0 + total n (fun j => f j.succ)
theorem total_map (f : A → A) (z : f 0 = 0) (h : ∀ a b, f (a + b) = f a + f b) :
    ∀ (n : Nat) (g : Fin n → A), f (total n g) = total n fun j => f (g j)
  | 0, _ => z
  | n + 1, g => by simp only [total]; rw [h, total_map f z h n]
theorem total_add : ∀ (n : Nat) (f g : Fin n → A), total n (fun j => f j + g j) = total n f + total n g
  | 0, _, _ => by simp only [total]; grind
  | n + 1, f, g => by simp only [total]; rw [total_add n]; grind
theorem total_zero : ∀ n : Nat, total n (fun _ => (0 : A)) = 0
  | 0 => rfl
  | n + 1 => by simp only [total]; rw [total_zero n]; grind
theorem total_one : ∀ (n : Nat) (k : Fin n) (f : Fin n → A), (∀ j, j ≠ k → f j = 0) → total n f = f k
  | 0, k, _, _ => k.elim0
  | n + 1, k, f, h => by
    induction k using Fin.cases with
    | zero =>
      simp only [total]
      rw [show (fun j : Fin n => f j.succ) = fun _ => 0 from funext fun j => h j.succ (Fin.succ_ne_zero j), total_zero]; grind
    | succ k =>
      simp only [total]
      rw [h 0 (fun e => Fin.succ_ne_zero k e.symm), total_one n k (fun j => f j.succ)
        (fun j hj => h j.succ (fun e => hj (Fin.succ_inj.mp e)))]; grind
end

section
variable {A K : Type} [Ring A] [Field K] [LE K] (O : Operators A K)

/-- The outcomes of a measurement: projectors that shut each other out and add up to the identity, none of them empty. -/
structure Outcomes (n : Nat) (p : Fin n → A) : Prop where
  own : ∀ j, O.star (p j) = p j
  sure : ∀ j, p j * p j = p j
  apart : ∀ j k, j ≠ k → p j * p k = 0
  all : total n p = 1
  ways : ∀ j, O.tr (p j) ≠ 0

/-- The complex number c + i d among the operators. -/
def number (c d : K) : A := O.real c + O.i * O.real d
/-- What the outcomes generate: a number at each. -/
def Generated (n : Nat) (p : Fin n → A) (a : A) : Prop := ∃ c d : Fin n → K, a = total n fun j => number O (c j) (d j) * p j
/-- The mean of a over the ways of each outcome: tr(p_j a) / tr(p_j) at the outcome j, with its imaginary part. -/
def mean (n : Nat) (p : Fin n → A) (a : A) : A :=
  total n fun j => number O (O.tr (p j * a) / O.tr (p j)) (- (O.tr (O.i * (p j * a)) / O.tr (p j))) * p j

variable {O}
theorem number_comm (c d : K) (a : A) : a * number O c d = number O c d * a := by
  unfold number
  rw [Semiring.left_distrib, Semiring.right_distrib, O.real_comm, ← Semiring.mul_assoc, O.i_comm, Semiring.mul_assoc O.i a, O.real_comm]
  grind
theorem number_zero (c : K) : number O c 0 = O.real c := by unfold number; rw [O.real_zero]; grind
theorem number_add (c d c' d' : K) : number O (c + c') (d + d') = number O c d + number O c' d' := by
  unfold number; rw [O.real_add, O.real_add]; grind
theorem number_real (t c d : K) : number O (t * c) (t * d) = O.real t * number O c d := by
  unfold number; rw [O.real_mul, O.real_mul, Semiring.left_distrib, ← Semiring.mul_assoc, ← Semiring.mul_assoc, O.i_comm]
theorem number_neg (c d : K) : number O (-c) (-d) = - number O c d := by
  have h := number_real (O := O) (-1) c d
  have m : O.real (-1 : K) = -1 := by
    have e := O.real_add (-1) 1
    rw [show (-1 : K) + 1 = 0 by grind, O.real_zero, O.real_one] at e; grind
  rw [m, show -1 * c = -c by grind, show -1 * d = -d by grind] at h
  rw [h]; grind
theorem number_i (c d : K) : number O (-d) c = O.i * number O c d := by
  have m := number_neg (O := O) d 0
  rw [show -(0 : K) = 0 by grind, number_zero, number_zero] at m
  unfold number; rw [m, Semiring.left_distrib, ← Semiring.mul_assoc, O.i_i]; grind
theorem tr_number (c d : K) (a : A) : O.tr (number O c d * a) = c * O.tr a + d * O.tr (O.i * a) := by
  unfold number
  rw [Semiring.right_distrib, O.tr_add, O.tr_real, O.real_comm, Semiring.mul_assoc, O.tr_real]

variable {n : Nat} {p : Fin n → A} (P : Outcomes O n p)
include P
theorem picks (c d : Fin n → K) (k : Fin n) : p k * total n (fun j => number O (c j) (d j) * p j) = number O (c k) (d k) * p k := by
  rw [total_map (p k * ·) (by grind) (fun a b => by grind), total_one n k]
  · rw [← Semiring.mul_assoc, number_comm, Semiring.mul_assoc, P.sure]
  · intro j hj
    rw [← Semiring.mul_assoc, number_comm, Semiring.mul_assoc, P.apart k j (fun e => hj e.symm)]; grind
end

section
variable {A K : Type} [Ring A] [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {O : Operators A K}

theorem tr_i_own (h : A) (hs : O.star h = h) : O.tr (O.i * h) = 0 := by
  have e := O.tr_star (O.i * h)
  rw [O.star_mul, hs, O.star_i, show h * -O.i = -(O.i * h) by rw [← O.i_comm]; grind, O.tr_neg] at e
  grind

variable {n : Nat} {p : Fin n → A} (P : Outcomes O n p)
include P

/-- What the outcomes generate is an algebra of records. -/
theorem generated : Algebra O (Generated O n p) := by
  refine ⟨⟨fun _ => 1, fun _ => 0, ?_⟩, ?_, ?_⟩
  · rw [← P.all]; congr 1; funext j; rw [number_zero, O.real_one]; grind
  · rintro a b ⟨c, d, rfl⟩ ⟨c', d', rfl⟩
    refine ⟨fun j => c j + -c' j, fun j => d j + -d' j, ?_⟩
    have e : (fun j => number O (c j + -c' j) (d j + -d' j) * p j)
        = fun j => number O (c j) (d j) * p j + -1 * (number O (c' j) (d' j) * p j) := by
      funext j; rw [number_add, number_neg]; grind
    rw [e, total_add, ← total_map (-1 * ·) (by grind) (fun a b => by grind)]; grind
  · rintro a ⟨c, d, ha⟩ own none
    have half : ∀ j, a * p j = O.real (c j) * p j := fun j => by
      have l : p j * a = number O (c j) (d j) * p j := by rw [ha]; exact picks P c d j
      have r : a * p j = O.star (number O (c j) (d j) * p j) := by rw [← l, O.star_mul, own, P.own]
      have ap : a * p j = p j * a := by
        rw [l, ha, total_map (· * p j) (by grind) (fun a b => by grind), total_one n j]
        · rw [Semiring.mul_assoc, P.sure]
        · intro k hk; rw [Semiring.mul_assoc, P.apart k j hk]; grind
      have s : O.star (number O (c j) (d j) * p j) = O.real (c j) * p j - O.i * (O.real (d j) * p j) := by
        unfold number
        rw [O.star_mul, P.own, O.star_add, O.star_mul, O.star_real, O.star_real, O.star_i, Semiring.left_distrib, O.real_comm]
        have : p j * (O.real (d j) * -O.i) = -(O.i * (O.real (d j) * p j)) := by
          rw [show p j * (O.real (d j) * -O.i) = -(p j * O.real (d j) * O.i) by grind, O.real_comm, O.i_comm]
        rw [this]; grind
      have t : number O (c j) (d j) * p j = O.real (c j) * p j + O.i * (O.real (d j) * p j) := by unfold number; grind
      have two : a * p j + a * p j = O.real (c j) * p j + O.real (c j) * p j := by
        rw (occs := [1]) [r]; rw [ap, l, s, t]; grind
      have h2 : O.real 2 * (a * p j) = O.real 2 * (O.real (c j) * p j) := by
        have dbl : ∀ x : A, O.real 2 * x = x + x := fun x => by
          rw [show (2 : K) = 1 + 1 by grind, O.real_add, O.real_one]; grind
        rw [dbl, dbl, two]
      have u : O.real (2 : K)⁻¹ * O.real 2 = 1 := by rw [← O.real_mul, ← O.real_one]; congr 1; grind
      have := congrArg (O.real (2 : K)⁻¹ * ·) h2
      simp only [← Semiring.mul_assoc, u] at this
      grind
    have z : ∀ j, a * p j = 0 := fun j => by
      have t := none (p j) ⟨fun k => if k = j then 1 else 0, fun _ => 0, by
        rw [total_one n j]
        · simp [number_zero, O.real_one]; grind
        · intro k hk; simp [hk, number_zero, O.real_zero]; grind⟩ (P.sure j) (P.own j)
      rw [half j, O.tr_real] at t
      have : c j = 0 := by have := P.ways j; grind
      rw [half j, this, O.real_zero]; grind
    have e : a = total n fun j => a * p j := by
      rw [← total_map (a * ·) (by grind) (fun a b => by grind), P.all]; grind
    rw [e, show (fun j => a * p j) = fun _ => 0 from funext z, total_zero]

theorem mean_square (a : A) : mean O n p (O.star a * a)
    = total n fun j => O.real (O.tr (O.star (a * p j) * (a * p j)) / O.tr (p j)) * p j := by
  unfold mean; congr 1; funext j
  have e : O.star (a * p j) * (a * p j) = p j * (O.star a * a) * p j := by rw [O.star_mul, P.own]; grind
  have u : O.tr (p j * (O.star a * a)) = O.tr (O.star (a * p j) * (a * p j)) := by
    have := O.tr_comm (p j * (O.star a * a)) (p j)
    rw [show p j * (p j * (O.star a * a)) = p j * p j * (O.star a * a) by grind, P.sure] at this
    rw [e, this]
  have v : O.tr (O.i * (p j * (O.star a * a))) = 0 := by
    have w := tr_i_own (O := O) (O.star (a * p j) * (a * p j)) (by rw [O.star_mul, O.star_star])
    rw [e, ← Semiring.mul_assoc, O.tr_comm, ← Semiring.mul_assoc, O.i_comm, Semiring.mul_assoc, ← Semiring.mul_assoc (p j), P.sure] at w
    exact w
  rw [u, v, show -((0 : K) / O.tr (p j)) = 0 by grind, number_zero]

/-- THEOREM "Records", for the outcomes of any measurement: the mean over the ways of each outcome is a positive linear map onto what the
outcomes generate, it leaves every element of this unchanged, and it keeps the trace. By `only_one`, no other map does. -/
theorem the_mean : Predicts O (Generated O n p) (mean O n p) := by
  refine ⟨fun a b => ?_, fun t a => ?_, fun a => ?_, fun a => ?_, fun a b => ?_, fun a => ⟨_, _, rfl⟩, ?_, fun a => ?_⟩
  · unfold mean; rw [← total_add]; congr 1; funext j
    rw [Semiring.left_distrib, Semiring.left_distrib, O.tr_add, O.tr_add, ← Semiring.right_distrib, ← number_add]
    congr 2 <;> grind
  · unfold mean; rw [total_map (O.real t * ·) (by grind) (fun a b => by grind)]; congr 1; funext j
    have e : p j * (O.real t * a) = O.real t * (p j * a) := by rw [← Semiring.mul_assoc, O.real_comm, Semiring.mul_assoc]
    have f : O.i * (O.real t * (p j * a)) = O.real t * (O.i * (p j * a)) := by rw [← Semiring.mul_assoc, O.real_comm, Semiring.mul_assoc]
    rw [e, f, O.tr_real, O.tr_real, ← Semiring.mul_assoc (O.real t) (number O _ _), ← number_real]; congr 2 <;> grind
  · unfold mean; rw [total_map (O.i * ·) (by grind) (fun a b => by grind)]; congr 1; funext j
    have e : p j * (O.i * a) = O.i * (p j * a) := by rw [← Semiring.mul_assoc, O.i_comm, Semiring.mul_assoc]
    have f : O.i * (O.i * (p j * a)) = -(p j * a) := by rw [← Semiring.mul_assoc, O.i_i]; grind
    rw [e, f, O.tr_neg, ← Semiring.mul_assoc O.i (number O _ _), ← number_i]; congr 2 <;> grind
  · rw [mean_square P, total_map O.star O.star_zero O.star_add]; congr 1; funext j
    rw [O.star_mul, P.own, O.star_real, O.real_comm]
  · rw [mean_square P, total_map (O.star b * ·) (by grind) (fun a b => by grind), total_map (· * b) (by grind) (fun a b => by grind)]
    have tr_total : ∀ (m : Nat) (g : Fin m → A), O.tr (total m g) = Rules.sum m fun j => O.tr (g j) := fun m => by
      induction m with
      | zero => intro g; exact O.tr_zero
      | succ m ih => intro g; simp only [total, Rules.sum]; rw [O.tr_add, ih]
    rw [tr_total]
    refine Means.sum_nonneg n _ fun j => ?_
    have e : O.star b * (O.real (O.tr (O.star (a * p j) * (a * p j)) / O.tr (p j)) * p j) * b
        = O.real (O.tr (O.star (a * p j) * (a * p j)) / O.tr (p j)) * (O.star (p j * b) * (p j * b)) := by
      have f : O.star (p j * b) * (p j * b) = O.star b * p j * b := by
        rw [O.star_mul, P.own, show O.star b * p j * (p j * b) = O.star b * (p j * p j) * b by grind, P.sure]
      rw [f, ← Semiring.mul_assoc (O.star b), O.real_comm]; grind
    rw [e, O.tr_real]
    have w : 0 ≤ O.tr (p j) := by have := O.pos (p j); rwa [P.own, P.sure] at this
    have c : 0 ≤ (O.tr (p j))⁻¹ := by
      have := OrderedRing.mul_nonneg w (Means.square_nonneg (O.tr (p j))⁻¹)
      have e : O.tr (p j) * (O.tr (p j))⁻¹ = 1 := Field.mul_inv_cancel (P.ways j)
      rwa [← Semiring.mul_assoc, e, Semiring.one_mul] at this
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (O.pos _) c) (O.pos _)
  · rintro a ⟨c, d, rfl⟩
    unfold mean; congr 1; funext j
    rw [picks P c d j]
    have z := tr_i_own (O := O) (p j) (P.own j)
    have e : O.i * (number O (c j) (d j) * p j) = number O (c j) (d j) * (O.i * p j) := by
      rw [← Semiring.mul_assoc, number_comm, Semiring.mul_assoc]
    have f : O.i * (O.i * p j) = -p j := by rw [← Semiring.mul_assoc, O.i_i]; grind
    rw [e, tr_number, tr_number, f, O.tr_neg, z]
    have w := P.ways j
    congr 2 <;> grind
  · have tr_total : ∀ (m : Nat) (g : Fin m → A), O.tr (total m g) = Rules.sum m fun j => O.tr (g j) := fun m => by
      induction m with
      | zero => intro g; exact O.tr_zero
      | succ m ih => intro g; simp only [total, Rules.sum]; rw [O.tr_add, ih]
    have e : O.tr a = O.tr (total n fun j => p j * a) := by
      rw [← total_map (· * a) (by grind) (fun a b => by grind), P.all]; congr 1; grind
    rw [e, tr_total]; unfold mean; rw [tr_total]
    refine Rules.sum_congr fun j => ?_
    have w := P.ways j
    rw [tr_number, tr_i_own (O := O) (p j) (P.own j)]; grind
end

/-! ## The map as an average over the changes that no record registers -/

section
variable {A K : Type} [Ring A] [Field K] [LE K]

/-- The changes that commute with every record, by blocks: in the block j they are all changes of m j states, and f j c d takes the state
d to the state c. -/
structure Changes (O : Operators A K) (J : Nat) (m : Fin J → Nat) (f : (j : Fin J) → Fin (m j) → Fin (m j) → A) : Prop where
  own : ∀ j c d, O.star (f j c d) = f j d c
  step : ∀ j c d e, f j c d * f j d e = f j c e
  apart : ∀ j c d d' e, d ≠ d' → f j c d * f j d' e = 0
  block : ∀ j j' c d c' d', j ≠ j' → f j c d * f j' c' d' = 0
  all : total J (fun j => total (m j) fun c => f j c c) = 1

/-- What commutes with all these changes: the algebra that the records generate, its own double commutant. -/
def Recorded {J : Nat} {m : Fin J → Nat} (f : (j : Fin J) → Fin (m j) → Fin (m j) → A) (a : A) : Prop :=
  ∀ j c d, f j c d * a = a * f j c d
/-- The average of a over the changes, each block's with the weight 1 / m j. -/
def average (O : Operators A K) {J : Nat} {m : Fin J → Nat} (f : (j : Fin J) → Fin (m j) → Fin (m j) → A) (a : A) : A :=
  total J fun j => O.real (Rules.num (m j))⁻¹ * total (m j) fun c => total (m j) fun d => f j c d * a * f j d c

theorem total_congr {n : Nat} {f g : Fin n → A} (h : ∀ j, f j = g j) : total n f = total n g := by rw [funext h]
theorem total_left (a : A) (n : Nat) (g : Fin n → A) : a * total n g = total n fun j => a * g j :=
  total_map (a * ·) (by grind) (fun a b => by grind) n g
theorem total_right (a : A) (n : Nat) (g : Fin n → A) : total n g * a = total n fun j => g j * a :=
  total_map (· * a) (by grind) (fun a b => by grind) n g
end

section
variable {A K : Type} [Ring A] [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
  {O : Operators A K}

theorem num_pos : ∀ n : Nat, (0 : K) ≤ Rules.num n ∧ (0 : K) < Rules.num (n + 1)
  | 0 => by have : (0 : K) < 1 := OrderedRing.zero_lt_one
            simp only [Rules.num]; grind
  | n + 1 => by have h := num_pos n; have : (0 : K) < 1 := OrderedRing.zero_lt_one
                simp only [Rules.num] at *; grind
theorem inv_nonneg (x : K) (h : 0 ≤ x) : 0 ≤ x⁻¹ := by
  by_cases e : x = 0
  · rw [e, Field.inv_zero]; grind
  · have := OrderedRing.mul_nonneg h (Means.square_nonneg x⁻¹)
    rwa [← Semiring.mul_assoc, Field.mul_inv_cancel e, Semiring.one_mul] at this
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem tr_total : ∀ (n : Nat) (g : Fin n → A), O.tr (total n g) = Rules.sum n fun j => O.tr (g j)
  | 0, _ => O.tr_zero
  | n + 1, g => by simp only [total, Rules.sum]; rw [O.tr_add, tr_total n]
omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem total_same (n : Nat) (a : A) : total n (fun _ => a) = O.real (Rules.num n) * a := by
  induction n with
  | zero => simp only [total, Rules.num]; rw [O.real_zero]; grind
  | succ n ih => simp only [total, Rules.num]; rw [ih, O.real_add, O.real_one]; grind
theorem scaled : ∀ (n : Nat) (g : Fin n → A), O.real (Rules.num n)⁻¹ * (O.real (Rules.num n) * total n g) = total n g
  | 0, _ => by simp only [total]; grind
  | n + 1, g => by
    have p := (num_pos (K := K) n).2
    rw [← Semiring.mul_assoc, ← O.real_mul, Field.inv_mul_cancel (by grind), O.real_one, Semiring.one_mul]
theorem scaled_sum : ∀ (n : Nat) (g : Fin n → K), (Rules.num n)⁻¹ * (Rules.num n * Rules.sum n g) = Rules.sum n g
  | 0, _ => by simp only [Rules.sum]; grind
  | n + 1, g => by
    have p := (num_pos (K := K) n).2
    rw [← Semiring.mul_assoc, Field.inv_mul_cancel (by grind), Semiring.one_mul]

variable {J : Nat} {m : Fin J → Nat} {f : (j : Fin J) → Fin (m j) → Fin (m j) → A} (C : Changes O J m f)
include C

/-- THEOREM "Records": the average over the changes that no record registers is a positive linear map onto what the records generate, it
leaves every element of this unchanged, and it keeps the trace. By `only_one`, no other map does. -/
theorem the_average : Predicts O (Recorded f) (average O f) := by
  have reals : ∀ (t : K) (x y : A), x * (O.real t * y) = O.real t * (x * y) := fun t x y => by
    rw [← Semiring.mul_assoc, O.real_comm, Semiring.mul_assoc]
  refine ⟨fun a b => ?_, fun t a => ?_, fun a => ?_, fun a => ?_, fun a b => ?_, fun a j c d => ?_, fun a h => ?_, fun a => ?_⟩
  · unfold average; rw [← total_add]; refine total_congr fun j => ?_
    rw [← Semiring.left_distrib, ← total_add]; congr 1; refine total_congr fun c => ?_
    rw [← total_add]; exact total_congr fun d => by grind
  · unfold average; rw [total_left]; refine total_congr fun j => ?_
    rw [reals, total_left (O.real t)]; congr 1; refine total_congr fun c => ?_
    rw [total_left]; exact total_congr fun d => by rw [reals, Semiring.mul_assoc]
  · have im : ∀ x y : A, x * (O.i * y) = O.i * (x * y) := fun x y => by rw [← Semiring.mul_assoc, O.i_comm, Semiring.mul_assoc]
    unfold average; rw [total_left]; refine total_congr fun j => ?_
    rw [reals, total_left O.i]; congr 1; refine total_congr fun c => ?_
    rw [total_left]; exact total_congr fun d => by rw [im, Semiring.mul_assoc]
  · unfold average; rw [total_map O.star O.star_zero O.star_add]; refine total_congr fun j => ?_
    rw [O.star_mul, O.star_real, O.real_comm, total_map O.star O.star_zero O.star_add]; congr 1; refine total_congr fun c => ?_
    rw [total_map O.star O.star_zero O.star_add]; refine total_congr fun d => ?_
    rw [O.star_mul, O.star_mul, O.star_mul, O.star_star, C.own, C.own]; grind
  · unfold average; rw [total_left, total_right, tr_total]
    refine Means.sum_nonneg J _ fun j => ?_
    rw [reals, Semiring.mul_assoc, O.tr_real, total_left, total_right, tr_total]
    refine OrderedRing.mul_nonneg (inv_nonneg _ (num_pos _).1) (Means.sum_nonneg _ _ fun c => ?_)
    rw [total_left, total_right, tr_total]
    refine Means.sum_nonneg _ _ fun d => ?_
    have e : O.star b * (f j c d * (O.star a * a) * f j d c) * b = O.star (a * (f j d c * b)) * (a * (f j d c * b)) := by
      rw [O.star_mul, O.star_mul, C.own]; grind
    rw [e]; exact O.pos _
  · have l : f j c d * average O f a = O.real (Rules.num (m j))⁻¹ * total (m j) fun e => f j c e * a * f j e d := by
      unfold average
      rw [total_left, total_one J j]
      · rw [reals, total_left, total_one (m j) d]
        · rw [total_left]; congr 1; exact total_congr fun e => by rw [← C.step j c d e]; grind
        · intro d' hd; rw [total_left, total_congr (g := fun _ => 0), total_zero]
          intro e; rw [← Semiring.mul_assoc, ← Semiring.mul_assoc, C.apart j c d d' e (fun x => hd x.symm)]; grind
      · intro j' hj; rw [reals, total_left, total_congr (g := fun _ => 0), total_zero]
        · grind
        · intro c'; rw [total_left, total_congr (g := fun _ => 0), total_zero]
          intro e; rw [← Semiring.mul_assoc, ← Semiring.mul_assoc, C.block j j' c d c' e (fun x => hj x.symm)]; grind
    have r : average O f a * f j c d = O.real (Rules.num (m j))⁻¹ * total (m j) fun e => f j c e * a * f j e d := by
      unfold average
      rw [total_right, total_one J j]
      · rw [Semiring.mul_assoc, total_right, total_one (m j) c]
        · rw [total_right]; congr 1; exact total_congr fun e => by rw [Semiring.mul_assoc, C.step]
        · intro c' hc; rw [total_right, total_congr (g := fun _ => 0), total_zero]
          intro e; rw [Semiring.mul_assoc, C.apart j e c' c d hc]; grind
      · intro j' hj; rw [Semiring.mul_assoc, total_right, total_congr (g := fun _ => 0), total_zero]
        · grind
        · intro c'; rw [total_right, total_congr (g := fun _ => 0), total_zero]
          intro e; rw [Semiring.mul_assoc, C.block j' j e c' c d hj]; grind
    rw [l, r]
  · have e : average O f a = total J fun j => total (m j) fun c => f j c c * a := by
      unfold average; refine total_congr fun j => ?_
      rw [total_congr (g := fun c => O.real (Rules.num (m j)) * (f j c c * a))]
      · rw [← total_left, scaled]
      · intro c
        rw [← total_same]; exact total_congr fun d => by rw [Semiring.mul_assoc, ← h j d c, ← Semiring.mul_assoc, C.step]
    rw [e, total_congr (g := fun j => total (m j) (fun c => f j c c) * a) (fun j => (total_right a _ _).symm), ← total_right, C.all,
      Semiring.one_mul]
  · have e : O.tr a = O.tr (total J fun j => total (m j) (fun c => f j c c) * a) := by
      rw [← total_right, C.all, Semiring.one_mul]
    unfold average; rw [e, tr_total, tr_total]; refine Rules.sum_congr fun j => ?_
    rw [O.tr_real, total_right, tr_total, tr_total, ← scaled_sum (m j) fun c => O.tr (f j c c * a)]; congr 1
    rw [← Rules.sum_const]; refine Rules.sum_congr fun c => ?_
    rw [tr_total]; refine Rules.sum_congr fun d => ?_
    rw [O.tr_comm, ← Semiring.mul_assoc, C.step]
end

end Records
end ChainTheory
