import ChainTheory.Weights

/- ChainTheory.Nets: Part S, nets: where a row ends, once to a hop, the price of an off-diagonal entry.
   Checks Sec. S15 (Couplings), Sec. S17 (Mass), and Sec. S27 (Gravity). -/

set_option autoImplicit false

namespace ChainTheory
namespace Nets

open Lean.Grind
open Rules (sum sum_add sum_mul sum_congr num)

/-! ## Where a row ends (Lemma "Where a row ends") -/

/-- A network of one piece without a loop: a qutrit, whose three ends are of one orientation (`true` for kets), a ququart, with two of
either, or two such networks joined by one row, which runs from a ket end to a bra end. -/
inductive Tree where
  | qutrit (ket : Bool)
  | ququart
  | join (a b : Tree)

namespace Tree
def n3 : Tree → Int | qutrit _ => 1 | ququart => 0 | join a b => n3 a + n3 b
def n4 : Tree → Int | qutrit _ => 0 | ququart => 1 | join a b => n4 a + n4 b
def chains : Tree → Int | qutrit _ => 0 | ququart => 0 | join a b => chains a + chains b + 1
/-- The free ends: a join uses up a ket end of the one network and a bra end of the other. -/
def kets : Tree → Int | qutrit k => if k then 3 else 0 | ququart => 2 | join a b => kets a + kets b - 1
def bras : Tree → Int | qutrit k => if k then 0 else 3 | ququart => 2 | join a b => bras a + bras b - 1
/-- Every join finds the ends that it takes. -/
def fits : Tree → Prop
  | qutrit _ => True | ququart => True
  | join a b => fits a ∧ fits b ∧ ((1 ≤ kets a ∧ 1 ≤ bras b) ∨ (1 ≤ bras a ∧ 1 ≤ kets b))

theorem counts : ∀ t : Tree, chains t = n3 t + n4 t - 1 ∧ kets t + bras t = n3 t + 2 * n4 t + 2
    ∧ 0 ≤ n3 t ∧ 0 ≤ n4 t ∧ 1 ≤ n3 t + n4 t
  | qutrit k => by cases k <;> decide
  | ququart => by decide
  | join a b => by
    have ha := counts a; have hb := counts b
    simp only [chains, n3, n4, kets, bras]; omega

/-- Lemma "Where a row ends" (i): of all networks of one piece and without a loop, just two have four free ends: one ququart, and two
qutrits that share a row. The qutrits are of unlike orientations, and either way two free ends are kets and two are bras. -/
theorem four_ends (t : Tree) (hf : fits t) (h : kets t + bras t = 4) :
    (t = ququart ∨ ∃ k, t = join (qutrit k) (qutrit (!k))) ∧ kets t = 2 ∧ bras t = 2 := by
  have hc := counts t
  match t, hf, h, hc with
  | qutrit k, _, h, _ => cases k <;> simp [kets, bras] at h
  | ququart, _, _, _ => exact ⟨Or.inl rfl, rfl, rfl⟩
  | join a b, hf, h, hc =>
    have ha := counts a; have hb := counts b
    simp only [n3, n4] at hc
    match a, b, ha, hb, hc, hf with
    | qutrit k, qutrit l, _, _, _, hf =>
      cases k <;> cases l <;> simp [fits, kets, bras] at hf ⊢
    | ququart, b, _, hb, hc, _ => simp only [n3, n4] at *; omega
    | qutrit _, ququart, _, _, hc, _ => simp only [n3, n4] at *; omega
    | join a1 a2, b, ha, hb, hc, _ =>
      have h1 := counts a1; have h2 := counts a2; simp only [n3, n4] at *; omega
    | qutrit _, join b1 b2, _, hb, hc, _ =>
      have h1 := counts b1; have h2 := counts b2; simp only [n3, n4] at *; omega

/-- (ii): the two qutrits have one qudit and one row more than the ququart, so as many loops, and the same free ends. -/
theorem same_outside (k : Bool) :
    let t := join (qutrit k) (qutrit (!k))
    n3 t + n4 t = n3 ququart + n4 ququart + 1 ∧ chains t = chains ququart + 1 ∧ kets t = kets ququart ∧ bras t = bras ququart := by
  cases k <;> decide
end Tree

/-- (iii), the counts: with q ququarts and p pairs of qutrits, x = q/p, an exchange of the two kinds at all nodes takes x to 1/x; if the
number is one in all networks, x is one. Then half of the ends OF THE OUTER ROWS lie at ququarts (4q of 4q + 4p), and a row, which has two
ends, has one such end in the mean. -/
theorem even_nodes (q p : Nat) (hp : 0 < p) (same : q * q = p * p) :
    q = p ∧ 2 * (4 * q) = 4 * q + 4 * p ∧ 4 * q = (4 * q + 4 * p) / 2 := by
  have h : q = p := by
    rcases Nat.lt_trichotomy q p with h | h | h
    · have := Nat.mul_lt_mul_of_lt_of_lt h h; omega
    · exact h
    · have := Nat.mul_lt_mul_of_lt_of_lt h h; omega
  subst h; omega

/-- The row that two qutrits share must be left out: with its two ends counted too, 4 of 10 ends, two fifths, lie at ququarts. -/
theorem inner_chain_left_out : 4 * 5 = 2 * (4 + (4 + 2)) := by decide

/-! ## Once to a hop (Lemma "Once to a hop") -/

/-- The corners of a cube with the side of one link length, in as many dimensions as the list is long. -/
def corners : List Int → List (List Int)
  | [] => [[]]
  | x :: xs => (corners xs).map (x :: ·) ++ (corners xs).map ((x + 1) :: ·)
def allEven (c : List Int) : Bool := c.all fun x => x % 2 == 0
def allOdd (c : List Int) : Bool := c.all fun x => x % 2 == 1

theorem one_corner (f : Int → Bool) (h : ∀ x, f (x + 1) = !f x) : ∀ v : List Int,
    ((corners v).filter fun c => c.all f).length = 1
  | [] => by simp [corners, List.filter]
  | x :: xs => by
    have ih := one_corner f h xs
    have e1 : ∀ y, ((fun c : List Int => c.all f) ∘ (y :: ·)) = fun c => f y && c.all f := by
      intro y; funext c; simp
    simp only [corners, List.filter_append, List.length_append, List.filter_map, List.length_map, e1, h x]
    cases f x <;> simp [ih]

/-- Lemma "Once to a hop" (iv), in any number of dimensions: of the corners of each cube of one link length, just one has all coordinates
even and just one all odd, so just one link of the net (one link length forward or back along every axis) spans the cube. -/
theorem one_link_to_a_cube (v : List Int) :
    ((corners v).filter allEven).length = 1 ∧ ((corners v).filter allOdd).length = 1 ∧ (corners v).length = 2 ^ v.length := by
  refine ⟨one_corner _ (fun x => ?_) v, one_corner _ (fun x => ?_) v, ?_⟩
  · rcases Int.emod_two_eq x with h | h <;> have : (x + 1) % 2 = 1 - x % 2 := by omega
    all_goals simp [this, h]
  · rcases Int.emod_two_eq x with h | h <;> have : (x + 1) % 2 = 1 - x % 2 := by omega
    all_goals simp [this, h]
  · induction v with
    | nil => rfl
    | cons x xs ih => simp only [corners, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]; omega

/-- The same count by volume: two points to 2^d cubes, 2^d links at each, two ends to a link. -/
theorem links_by_volume (d : Nat) : 2 * 2 ^ d / 2 = 2 ^ d := by omega

section
variable {K : Type} [CommRing K]
/-- Lemma "Once to a hop" (iii): with N pairs to a hop and q the chance that the next one comes before the hop is over, a hop finds a pair
with the chance N (1 - q). Both chances are one half (2 N (1 - q) = 1 and 2 q = 1) at N = 1 alone. The formula N (1 - q) is a known result,
a hypothesis here. -/
theorem once (N q : K) (h1 : 2 * (N * (1 - q)) = 1) (h2 : 2 * q = 1) : N = 1 := by grind
/-- And at N = 1 with q = 1/2 both are. -/
theorem once_converse (q : K) (h2 : 2 * q = 1) : 2 * ((1 : K) * (1 - q)) = 1 := by grind
/-- One swap to N/x^2 bits: l^2 = N a, and x swaps to a hop come to the length T with x^2 T = l^2. -/
theorem swaps_to_bits (l a N x T : K) (h : l * l = N * a) (hT : x * x * T = l * l) : x * x * T = N * a := by rw [hT, h]
/-- Lemma "Once to a hop" (iii), the number of pairs in a hop at N = 1: n pairs with the chance 1/2^(n+1). The first m chances add up to 1 -
1/2^m (times 2^m here). -/
def firstChances : Nat → Nat | 0 => 0 | m + 1 => 2 * firstChances m + 1
theorem firstChances_eq : ∀ m, firstChances m + 1 = 2 ^ m
  | 0 => rfl
  | m + 1 => by have := firstChances_eq m; simp only [firstChances, Nat.pow_succ]; omega
end

/-! ## The price of an off-diagonal entry (Lemma "The price of an off-diagonal entry") -/

/-- The four Pauli operators of a qubit, the identity among them, entries in Z[i]. -/
def pauli : List (Mat GI) := [[[.one, .zero], [.zero, .one]], [[.zero, .one], [.one, .zero]],
  [[.zero, ⟨0, -1⟩], [⟨0, 1⟩, .zero]], [[.one, .zero], [.zero, ⟨-1, 0⟩]]]
def words3 : List (Nat × Nat × Nat) := (List.range 64).map fun n => (n / 16, n / 4 % 4, n % 4)
/-- Tr P* Q of two products of three such operators, one on each qubit: the product of the three traces. -/
def overlap (p q : Nat × Nat × Nat) : GI :=
  let t := fun a b => Mat.traceG (Mat.mulG (pauli.getD a []) (pauli.getD b []))
  GI.mul (t p.1 q.1) (GI.mul (t p.2.1 q.2.1) (t p.2.2 q.2.2))

/-- The changes of the fixed state of three qubits: the operators on them, the scale among them. 64 products are orthogonal, each of square
8, so there are 4^3 independent operators. -/
theorem three_qubits_fixed :
    (words3.all fun p => words3.all fun q => overlap p q == if p = q then GI.ofInt 8 else GI.zero) = true
      ∧ words3.length = 4 ^ 3 := by decide +kernel

/-- Lemma "The price of an off-diagonal entry", the numbers: 36^3 - 4^3 in place of 36^3 - 4^2, so each S_1 gains 2915/2912, and the entry
the square of it, between 1.0020 and 1.0021. That the state of the third qubit is fixed is the lemma's reasoned step. -/
theorem step_price :
    36 ^ 3 - 4 ^ 3 = 46592 ∧ 36 ^ 3 - 4 ^ 2 = 46640 ∧ 46640 * 2912 = 46592 * 2915
      ∧ 10020 * 2912 ^ 2 < 10000 * 2915 ^ 2 ∧ 10000 * 2915 ^ 2 < 10021 * 2912 ^ 2 := by decide

/-! ## How the directions come in (Lemma "How the directions come in") and other algebra -/

section
variable {K : Type} [CommRing K]

/-- Lemma "How the directions come in", its equation: with D = 4 - 2 L, where L is the slope d ln w/d ln T (so w L is dw/d
ln T), the polarizations bring [4 - (D - 2)/6] w = (11/3) w + (1/3) w L. Six times both sides. -/
theorem missing_polarizations (D L w : K) (h : D = 4 - 2 * L) : (6 * 4 - (D - 2)) * w = 2 * 11 * w + 2 * (w * L) := by
  rw [h]; grind
/-- The polarizations: D - 2 of them, two of which turn (4 h^2 = 4 each), bring 8 - (D - 2)/3; half of it is the bracket. -/
theorem polarizations (D : K) : 3 * (4 + 4) - (D - 2) = 6 * 4 - (D - 2) := by grind
end

/-- Lemma "How the directions come in" (i), the count: with V sites and E links in one piece, E - V + 1 closed loops and V - 1 changes of
basis make up the E links; links less sites to a cell are two on the cubic, the diamond, and the srs net; and the constant beside the
logarithm, 67/9 less 64/9, is the 1/3 of the lemma. -/
theorem two_polarizations (V E : Int) : (E - V + 1) + (V - 1) = E
    ∧ (3 - 1 = 2 ∧ 4 - 2 = 2 ∧ 6 - 4 = (2 : Nat)) ∧ 3 * (67 - 64) = (9 : Nat) := by
  refine ⟨by omega, by decide, by decide⟩

section
variable {K : Type} [Field K]

/-- Lemma "Where a path ends" (iii): on a wave k, the weight e^(-T/T0) leaves 1/(k^2 + 1/T0), the share f = u^2/(1 + u^2) of 1/k^2
with u^2 = k^2 T0; and the share is even, f(1/u) = 1 - f(u). -/
theorem share_of_a_wave (k2 T0 : K) (hk : k2 ≠ 0) (hT : T0 ≠ 0) (h : 1 + k2 * T0 ≠ 0) :
    (k2 + T0⁻¹)⁻¹ = (k2 * T0) * (1 + k2 * T0)⁻¹ * k2⁻¹ := by
  have e : k2 + T0⁻¹ = (1 + k2 * T0) * T0⁻¹ := by grind
  rw [e]; grind
theorem share_even (u2 : K) (hu : u2 ≠ 0) (h : 1 + u2 ≠ 0) :
    u2⁻¹ * (1 + u2⁻¹)⁻¹ = 1 - u2 * (1 + u2)⁻¹ := by
  have e : 1 + u2⁻¹ = (1 + u2) * u2⁻¹ := by grind
  rw [e]; grind

/-- Lemma "What an open network leaves" (i): the open state solved for, (l^2 - q^2) T = l^2 k' in units where B = k'^2: the move is B
l^2/(l^2 - q^2) beside -A; and (ii): with B = 0 it is -A at every q. -/
theorem open_move (l2 q2 A B : K) (h : l2 - q2 ≠ 0) :
    (-A + B * (l2 * (l2 - q2)⁻¹)) * (l2 - q2) = -A * (l2 - q2) + B * l2 ∧ (B = 0 → -A + B * (l2 * (l2 - q2)⁻¹) = -A) := by
  constructor
  · grind
  · intro h; rw [h]; grind

/-- Lemma "A turn counts its ways" (iii): with m states in between, each reached by as many ways, the number is n1 n2/m. -/
theorem turn_ways (n1 n2 m : K) (hm : m ≠ 0) : m * (n1 * m⁻¹ * (n2 * m⁻¹)) = n1 * n2 * m⁻¹ := by grind

/-- Lemma "The mass at a sure swap" (i): a slot gives a photon with the chance a0, a gluon with the chance p = C_F a_q, or nothing; where a
swap is sure, nothing has no chance, so C_F a_q + a0 = 1. -/
theorem sure_swap (a0 p none CF aq : K) (hC : CF ≠ 0) (all : a0 + p + none = 1) (sure : none = 0) (haq : aq = p * CF⁻¹) :
    CF * aq + a0 = 1 := by rw [haq]; grind
/-- Lemma "The mass at a sure swap" (iii): the length l'/l with (9/2 pi) L = (9/4) k has L = pi k/2; and Lemma "A mass without a scheme"
(ii): with three light flavors the first orders of the two runnings, 12 and 33 - 2 * 3, are as 4 to 9. -/
theorem mass_length (k L pi : K) (h9 : (9 : K) ≠ 0) (h : 2 * 9 * L = 9 * k * pi) : 2 * L = k * pi := by grind
theorem four_ninths : 9 * 12 = 4 * (33 - 2 * 3) := by decide
end

/-- Lemma "Where a path ends" (ii): if the chances that there is none multiply over stretches, only the powers of one weight do it at every
whole number of stretches (an exponential). -/
theorem only_an_exponential {K : Type} [CommRing K] (W : Nat → K) (h0 : W 0 = 1) (h : ∀ m n, W (m + n) = W m * W n) :
    ∀ n, W n = W 1 ^ n
  | 0 => by rw [h0, Semiring.pow_zero]
  | n + 1 => by rw [h, only_an_exponential W h0 h n, Semiring.pow_succ]

/-- Lemma "Which body ends a cloud" (i): a wave shorter than any of several bodies is shorter than the largest, and the other way
round. -/
theorem largest_body (l : Nat) (sizes : List Nat) : (∃ s ∈ sizes, l < s) ↔ l < sizes.foldr max 0 := by
  induction sizes with
  | nil => simp
  | cons s ss ih => simp only [List.mem_cons, List.foldr_cons, exists_eq_or_imp, ih]; omega

/-- Lemma "As good as none contains both", its density: with c closings to the volume of a horizon, two units each, no horizon with both, a horizon
counts 2 c closings; this is twelve, and it is the number of units in that volume. -/
theorem twelve_units (c counted units : Nat) (h : counted = 2 * c) (hu : units = 2 * c) (h12 : counted = 12) : units = 12 := by
  omega

/-! ## Count and chance (Lemma "Count and chance") -/

section
variable {K : Type} [CommRing K]
/-- Lemma "Count and chance" (ii), for a state that is mixed over the ways that sigma names: with s_i = log2 sigma_i and r_i = log2
rho_i, the pairs beside the fields have T + sum rho s bits in the mean, and with the entropy added T - D(rho | sigma). -/
theorem count_and_chance (n : Nat) (T : K) (rho s r : Fin n → K) (one : sum n rho = 1) :
    sum n (fun i => rho i * (T + s i)) = T + sum n (fun i => rho i * s i)
    ∧ sum n (fun i => rho i * (T + s i)) + sum n (fun i => rho i * (0 - r i)) = T - sum n (fun i => rho i * (r i - s i)) := by
  have h1 : sum n (fun i => rho i * (T + s i)) = T * sum n rho + sum n (fun i => rho i * s i) := by
    rw [← sum_mul, ← sum_add]; exact sum_congr fun i => by grind
  constructor
  · rw [h1, one]; grind
  · have h2 : sum n (fun i => rho i * (r i - s i)) = (0 - 1) * sum n (fun i => rho i * (0 - r i)) + (0 - 1) * sum n (fun i => rho i * s i) := by
      rw [← sum_mul, ← sum_mul, ← sum_add]; exact sum_congr fun i => by grind
    rw [h1, h2, one]; grind
end
end Nets
end ChainTheory
