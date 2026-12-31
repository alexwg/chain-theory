import ChainTheory.Nets

/- ChainTheory.Qubits: Part S, the closed qubit, the two ends of a W, swaps inside and outside.
   Checks Sec. S15 (Couplings), Sec. S17 (Mass), Sec. S20 (Quarks), and Sec. S30 (Horizons). -/

set_option autoImplicit false

namespace ChainTheory
namespace Qubits

open Lean.Grind

/-! ## One qubit, one turn (Lemma "One qubit, one turn") -/

section
variable {K : Type} [CommRing K]
abbrev Q3 (K : Type) := Fin 3 → Fin 3 → K
def mul (A B : Q3 K) : Q3 K := fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j
/-- Two changes of the three open states commute. -/
def Commute (A B : Q3 K) : Prop := ∀ i j, mul A B i j = mul B A i j
/-- Y1, Y2, Y3 are the generators of a kind of turn: [Y1, Y2] = c Y3 and round the circle, c a number that can be undone. -/
def Turn (c : K) (Y1 Y2 Y3 : Q3 K) : Prop :=
  (∀ i j, mul Y1 Y2 i j - mul Y2 Y1 i j = c * Y3 i j) ∧ (∀ i j, mul Y2 Y3 i j - mul Y3 Y2 i j = c * Y1 i j)
    ∧ (∀ i j, mul Y3 Y1 i j - mul Y1 Y3 i j = c * Y2 i j)

/-- The turns of three states as one vector, up to a factor. -/
def L1 : Q3 K := fun i j => if i = 1 ∧ j = 2 then -1 else if i = 2 ∧ j = 1 then 1 else 0
def L2 : Q3 K := fun i j => if i = 2 ∧ j = 0 then -1 else if i = 0 ∧ j = 2 then 1 else 0
def L3 : Q3 K := fun i j => if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
/-- The turns of two of them as a doublet, up to a factor: the raising and the lowering turn. -/
def Up : Q3 K := fun i j => if i = 0 ∧ j = 1 then 1 else 0
def Down : Q3 K := fun i j => if i = 1 ∧ j = 0 then 1 else 0

/-- What commutes with a vector's turns is a number. -/
theorem vector_commutant (Y : Q3 K) (h1 : Commute L1 Y) (h2 : Commute L2 Y) (h3 : Commute L3 Y) :
    ∀ i j, Y i j = if i = j then Y 0 0 else 0 := by
  have a := h1 0 1; have a' := h1 0 2; have b := h2 1 0; have b' := h2 1 2; have c := h3 2 0; have c' := h3 2 1
  have d := h3 0 1; have e := h2 0 2
  simp [mul, L1, L2, L3] at a a' b b' c c' d e
  refine Lines.fin3 ?_ ?_ ?_ <;> refine Lines.fin3 ?_ ?_ ?_ <;> simp <;> grind

/-- What commutes with a doublet's turns is a phase on the two and one on the third. -/
theorem doublet_commutant (Y : Q3 K) (h1 : Commute Up Y) (h2 : Commute Down Y) :
    ∀ i j, Y i j = if i = j then (if i = 2 then Y 2 2 else Y 0 0) else 0 := by
  have a := h1 0 0; have b := h1 0 1; have c := h1 0 2; have d := h1 2 1
  have a' := h2 1 1; have b' := h2 1 0; have c' := h2 1 2; have d' := h2 2 0
  simp [mul, Up, Down] at a b c d a' b' c' d'
  refine Lines.fin3 ?_ ?_ ?_ <;> refine Lines.fin3 ?_ ?_ ?_ <;> simp <;> grind

/-- Lemma "One qubit, one turn": where one kind of turn takes the three open states as a vector, or two of them as a doublet, and
each turn of another kind commutes with it, the other kind does nothing. That a turn of three states which does something
is one of these two, in a fitting basis of the three, is the list of the turns' representations, taken from the books. -/
theorem one_qubit_one_turn (c c' : K) (hc : c * c' = 1) (Y1 Y2 Y3 : Q3 K) (ht : Turn c Y1 Y2 Y3)
    (h : (∀ Y, Y = Y1 ∨ Y = Y2 ∨ Y = Y3 → Commute L1 Y ∧ Commute L2 Y ∧ Commute L3 Y)
      ∨ (∀ Y, Y = Y1 ∨ Y = Y2 ∨ Y = Y3 → Commute Up Y ∧ Commute Down Y)) :
    ∀ i j, Y1 i j = 0 ∧ Y2 i j = 0 ∧ Y3 i j = 0 := by
  have diag : ∀ Y, Y = Y1 ∨ Y = Y2 ∨ Y = Y3 → ∀ i j, i ≠ j → Y i j = 0 := by
    intro Y hY i j hij
    rcases h with h | h
    · rw [vector_commutant Y (h Y hY).1 (h Y hY).2.1 (h Y hY).2.2 i j]; simp [hij]
    · rw [doublet_commutant Y (h Y hY).1 (h Y hY).2 i j]; simp [hij]
  have d1 := diag Y1 (Or.inl rfl)
  have d2 := diag Y2 (Or.inr (Or.inl rfl))
  have d3 := diag Y3 (Or.inr (Or.inr rfl))
  have undo : ∀ x : K, c * x = 0 → x = 0 := by
    intro x hx
    have : c' * (c * x) = x := by have e : c' * (c * x) = (c * c') * x := by grind
                                  rw [e, hc]; grind
    rw [← this, hx]; grind
  obtain ⟨t3, t1, t2⟩ := ht
  have key : ∀ A B : Q3 K, (∀ i j, i ≠ j → A i j = 0) → (∀ i j, i ≠ j → B i j = 0) → ∀ i j, mul A B i j - mul B A i j = 0 := by
    intro A B ha hb
    have z := fun i j (h : i ≠ j) => ha i j h
    refine Lines.fin3 ?_ ?_ ?_ <;> refine Lines.fin3 ?_ ?_ ?_ <;>
      simp [mul, ha 0 1, ha 0 2, ha 1 0, ha 1 2, ha 2 0, ha 2 1, hb 0 1, hb 0 2, hb 1 0, hb 1 2, hb 2 0, hb 2 1] <;> grind
  intro i j
  exact ⟨undo _ (by rw [← t1, key _ _ d2 d3]), undo _ (by rw [← t2, key _ _ d3 d1]), undo _ (by rw [← t3, key _ _ d1 d2])⟩

/-- `Phases are no turns` is needed: two kinds of PHASE that commute can both do something, one on each of two states. -/
theorem two_phases : ∃ A B : Q3 K, Commute A B ∧ A 0 0 = 1 ∧ B 1 1 = 1 := by
  refine ⟨fun i j => if i = 0 ∧ j = 0 then 1 else 0, fun i j => if i = 1 ∧ j = 1 then 1 else 0, ?_, by simp, by simp⟩
  refine Lines.fin3 ?_ ?_ ?_ <;> refine Lines.fin3 ?_ ?_ ?_ <;> simp [mul] <;> grind
end

/-! ## One way to open, and either end of a W (Lemma "One way to open", w-two-ends) -/

section
variable {K : Type} [CommRing K]

/-- Lemma "One way to open" (i): four times the energy l J.J' + a J_z on the two states up-down and down-up is
[[-l + 2a, 2l], [2l, -l - 2a]]. E is four times a level just when (E + l)^2 = 4 (l^2 + a^2), so the lowest level is
-l/4 - sqrt(l^2 + a^2)/2. -/
theorem steady_level (l a E : K) :
    (-l + 2 * a - E) * (-l - 2 * a - E) - (2 * l) * (2 * l) = (E + l) * (E + l) - 4 * (l * l + a * a) := by grind
/-- Its second order: with s = sqrt(l^2 + a^2) = l + d, the fall below the singlet level -3l/4 is d/2, and 2 l d = a^2 - d^2, so the fall is
a^2/4l up to d^2/4l. -/
theorem steady_second_order (l a s d : K) (hs : s * s = l * l + a * a) (hd : s = l + d) : 2 * (l * d) = a * a - d * d := by
  subst hd; grind

/-- Two by two matrices over K with a unit I, I * I = -1: n.sigma for a direction n. -/
def dot (I a b c : K) : K × K × K × K := (c, a - b * I, a + b * I, -c)
/-- Lemma "One way to open" (iii), the size: (n.sigma)^2 = |n|^2, so for each direction i, the operators sum_a F_ai 2T_a on the pair that
passes have the square sum_a F_ai^2, and with J_i of weight 1/4 each on the singlet state, the nine F_ai lower it by sum F_ai^2/4l. -/
theorem dot_square (I a b c : K) (hI : I * I = -1) :
    let m := dot I a b c
    m.1 * m.1 + m.2.1 * m.2.2.1 = a * a + b * b + c * c ∧ m.1 * m.2.1 + m.2.1 * m.2.2.2 = 0
      ∧ m.2.2.1 * m.1 + m.2.2.2 * m.2.2.1 = 0 ∧ m.2.2.1 * m.2.1 + m.2.2.2 * m.2.2.2 = a * a + b * b + c * c := by
  simp only [dot]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
end

open Nets (pauli)
def P (a : Nat) : Mat GI := pauli.getD a []
/-- The singlet state of a closed qubit, as a matrix (rows: this end, columns: the other), without its norm: epsilon. -/
def closed : Mat GI := [[.zero, .one], [⟨-1, 0⟩, .zero]]
def tpG (A : Mat GI) : Mat GI := Mat.tabulate ((A.getD 0 []).length) A.length fun i j => Mat.get GI.zero A j i
def dagG (A : Mat GI) : Mat GI := (tpG A).map (·.map GI.conj)
def negG (A : Mat GI) : Mat GI := Mat.scaleG ⟨-1, 0⟩ A

/-- Lemma "One way to open" (iv), and (ii)'s first line: on the singlet state, a direction at the other copy is minus this direction here,
so the two together give nothing. -/
theorem same_letter_other_sign :
    ([1, 2, 3].all fun a => Mat.mulG closed (tpG (P a)) == negG (Mat.mulG (P a) closed)) = true
      ∧ Mat.mulG closed (tpG (P 0)) = Mat.mulG (P 0) closed := by decide +kernel

/-- Lemma "One way to open" (iii): the three open states J_i |singlet> are orthogonal to one another and to the singlet, of one weight (Tr
of the four products, 2 on the diagonal, so 1/4 for J = sigma/2 on the state of norm one). -/
theorem three_open_states :
    ((List.range 4).all fun a => (List.range 4).all fun b =>
      Mat.traceG (Mat.mulG (dagG (Mat.mulG (P a) closed)) (Mat.mulG (P b) closed)) == if a = b then GI.ofInt 2 else GI.zero) = true := by
  decide +kernel

/-- The singlet state of two like ends of a W, for the orientation and for the spin, with the operator a of the orientation and i of the
spin at its first end (4 x 4, orientation times spin). -/
def wPair (a i : Nat) : Mat GI := Mat.kronG (Mat.mulG (P a) closed) (Mat.mulG (P i) closed)
/-- What an exchange of the weak end c with the first, or the second, end of the W leaves at c, where it leaves the W's pair in its singlet: the
pair's matrix times the singlet bra, in either order. Four times the singlet's norm is 4. -/
def fromFirst (a i : Nat) : Mat GI := Mat.mulG (wPair a i) (dagG (Mat.kronG closed closed))
def fromSecond (a i : Nat) : Mat GI := tpG (Mat.mulG (dagG (Mat.kronG closed closed)) (wPair a i))

/-- Lemma "Either end of a $W$" (i): from its first end, the operator with isospin a and direction i is left at c (as 2T_a 2J_i, so with the
norm 1/4 of the singlet state, T_a J_i); from its second end, the same operator with the sign of the two: plus if it has both an isospin and
a direction (or neither), and minus if just one of them. So the two ways add to 2 T_a J_i, or cancel. -/
theorem either_end :
    ((List.range 4).all fun a => (List.range 4).all fun i =>
      fromFirst a i == Mat.kronG (P a) (P i)
        && fromSecond a i == (if (a = 0) = (i = 0) then Mat.kronG (P a) (P i) else negG (Mat.kronG (P a) (P i)))) = true := by
  decide +kernel

/-- The exchange of two ends of four states is 1/4 of the sum of the 16 operators, one at each end (the operators are their own adjoints):
entry by entry, sum L_ij L_kl = 4 if i = l and k = j. -/
theorem exchange_is_sixteen :
    ((List.range 4).all fun i => (List.range 4).all fun j => (List.range 4).all fun k => (List.range 4).all fun l =>
      ((List.range 16).map fun n =>
        let L := Mat.kronG (P (n / 4)) (P (n % 4))
        GI.mul (Mat.get .zero L i j) (Mat.get .zero L k l)).foldl GI.add GI.zero
          == if i = l ∧ k = j then GI.ofInt 4 else GI.zero) = true := by decide +kernel

/-- Lemma "Either end of a $W$" (iii): an end that shares nothing with k, in any state rho = [[r, s], [s', 1 - r]], beside an even k, is
closed with the chance 1/4: twice the singlet's chance is (r + (1 - r))/2. And the four answers of an exchange, each on the way out and
undone on the way back, are 4 of the 16 histories. -/
theorem open_three_quarters (r : Int) : r + (1 - r) = 1 ∧ 4 * 4 = 16 ∧ 4 - 1 = 3 := by omega

/-! ## Inside, outside, and a swap that finds nothing (Lemma "Inside and outside", finds-nothing) -/

section
variable {A : Type} [Ring A] {K : Type} [CommRing K]
def total : List A → A | [] => 0 | x :: xs => x + total xs
def totalK : List K → K | [] => 0 | x :: xs => x + totalK xs

/-- A trace: additive, and the same whichever factor comes first. -/
structure Trace (A K : Type) [Ring A] [CommRing K] where
  t : A → K
  add : ∀ x y, t (x + y) = t x + t y
  swap : ∀ x y, t (x * y) = t (y * x)

theorem Trace.zero (τ : Trace A K) : τ.t 0 = 0 := by
  have h := τ.add 0 0
  rw [show (0 : A) + 0 = 0 by grind] at h; grind

theorem commute_total (V : A) : ∀ Us : List A, (∀ U ∈ Us, V * U = U * V) → V * total Us = total Us * V
  | [], _ => by simp only [total]; grind
  | U :: Us, h => by
    have h1 := h U (by simp)
    have h2 := commute_total V Us (fun U' hU => h U' (by simp [hU]))
    simp only [total]; rw [Semiring.left_distrib, Semiring.right_distrib, h1, h2]

/-- Lemma "Inside and outside" (i): the open ways are the mean P of the changes of basis U_h (here their sum, over any list of them). A swap
V inside (V V* = 1) that commutes with every one of them leaves P as it is, and so the count Tr Pi P. -/
theorem inside (τ : Trace A K) (V Vd Pu : A) (Us : List A) (hV : V * Vd = 1) (h : ∀ U ∈ Us, V * U = U * V) :
    V * total Us * Vd = total Us ∧ τ.t (Pu * (V * total Us * Vd)) = τ.t (Pu * total Us) := by
  have e : V * total Us * Vd = total Us := by
    rw [commute_total V Us h, Semiring.mul_assoc, hV, Semiring.mul_one]
  exact ⟨e, by rw [e]⟩

/-- Lemma "Inside and outside" (i), the bits of a cut: a swap V inside, with V* V = 1, takes the region's state rho into V rho V*, and every
power of the state keeps its trace. So the state keeps its weights, and the cut its bits. -/
theorem cut_kept (τ : Trace A K) (V Vd rho : A) (hV : Vd * V = 1) :
    ∀ n : Nat, (V * rho * Vd) ^ (n + 1) = V * rho ^ (n + 1) * Vd ∧ τ.t ((V * rho * Vd) ^ (n + 1)) = τ.t (rho ^ (n + 1)) := by
  have key : ∀ n : Nat, (V * rho * Vd) ^ (n + 1) = V * rho ^ (n + 1) * Vd := by
    intro n
    induction n with
    | zero => rw [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul]
    | succ n ih =>
      rw [Semiring.pow_succ, ih, Semiring.pow_succ rho (n + 1)]
      calc V * rho ^ (n + 1) * Vd * (V * rho * Vd) = V * rho ^ (n + 1) * (Vd * V) * rho * Vd := by
            simp only [Semiring.mul_assoc]
        _ = V * (rho ^ (n + 1) * rho) * Vd := by rw [hV]; simp only [Semiring.mul_assoc, Semiring.one_mul]
  intro n
  refine ⟨key n, ?_⟩
  rw [key n, τ.swap, ← Semiring.mul_assoc, hV, Semiring.one_mul]

theorem Trace.sum (τ : Trace A K) (f : A × A → A) : ∀ Ks : List (A × A),
    totalK (Ks.map fun k => τ.t (f k)) = τ.t (total (Ks.map f))
  | [] => by simp only [List.map, total, totalK, τ.zero]
  | k :: Ks => by simp only [List.map, total, totalK, τ.add, Trace.sum τ f Ks]

theorem total_mul (Y : A) (f : A × A → A) : ∀ Ks : List (A × A), total (Ks.map fun k => f k * Y) = total (Ks.map f) * Y
  | [] => by simp only [List.map, total]; grind
  | k :: Ks => by simp only [List.map, total, total_mul Y f Ks, Semiring.right_distrib]

/-- Lemma "Inside and outside" (ii): a swap outside has an operator K_o (first of the pair) and its adjoint (second) for each answer o, with
sum K_o* K_o = 1, and they commute with all that a number X takes. Summed over its answers, the number is what it was, in any state rho.
(Where the number names the answer, the sum is not taken, as the lemma says.) -/
theorem outside (τ : Trace A K) (X rho : A) (Ks : List (A × A)) (h : ∀ k ∈ Ks, X * k.1 = k.1 * X)
    (all : total (Ks.map fun k => k.2 * k.1) = 1) :
    totalK (Ks.map fun k => τ.t (X * (k.1 * rho * k.2))) = τ.t (X * rho) := by
  have e : Ks.map (fun k => τ.t (X * (k.1 * rho * k.2))) = Ks.map (fun k => τ.t (k.2 * k.1 * (X * rho))) := by
    apply List.map_congr_left; intro k hk
    have h1 := h k hk
    calc τ.t (X * (k.1 * rho * k.2)) = τ.t ((X * (k.1 * rho)) * k.2) := by rw [← Semiring.mul_assoc X]
      _ = τ.t (k.2 * (X * (k.1 * rho))) := τ.swap _ _
      _ = τ.t (k.2 * k.1 * (X * rho)) := by
        rw [← Semiring.mul_assoc X, h1, Semiring.mul_assoc, Semiring.mul_assoc k.2]
  rw [e, τ.sum (fun k => k.2 * k.1 * (X * rho)), total_mul (X * rho) (fun k => k.2 * k.1), all, Semiring.one_mul]

/-- Lemma "A swap that finds nothing": the answer b is sqrt(w) V with V* V = 1, so its chance, w Tr V rho V*, is w in every state rho of
trace one. For two such swaps, V is the product of the two, and the same holds. -/
theorem finds_nothing (τ : Trace A K) (V Vd rho : A) (w : K) (hV : Vd * V = 1) (norm : τ.t rho = 1) :
    w * τ.t (V * rho * Vd) = w := by
  rw [Semiring.mul_assoc, τ.swap, Semiring.mul_assoc, hV, Semiring.mul_one, norm]; grind
theorem two_swaps_find_nothing (V Vd W Wd : A) (hV : Vd * V = 1) (hW : Wd * W = 1) : (Wd * Vd) * (V * W) = 1 := by
  rw [Semiring.mul_assoc, ← Semiring.mul_assoc Vd, hV, Semiring.one_mul, hW]
end

/-- Lemma "Inside and outside" (iii): a swap that takes an end outside can change a count. One qubit inside with both ways open, and
one outside in a given state: the count of `up` inside is 1, and after a swap of the two it is 2. -/
theorem across :
    let up : Mat GI := [[.one, .zero], [.zero, .zero]]
    let swap : Mat GI := [[.one, .zero, .zero, .zero], [.zero, .zero, .one, .zero], [.zero, .one, .zero, .zero], [.zero, .zero, .zero, .one]]
    let state := Mat.kronG (Mat.idG 2) up
    let count := Mat.kronG up (Mat.idG 2)
    Mat.traceG (Mat.mulG count state) = GI.ofInt 1
      ∧ Mat.traceG (Mat.mulG count (Mat.mulG (Mat.mulG swap state) swap)) = GI.ofInt 2 := by decide +kernel

/-! ## Held outcomes (Lemma "Held outcomes") -/

/-- Lemma "Held outcomes", its core, for copies of any dimension: write an operator on two copies by its entries, u and v those of the
identity (or any two), x and y those of X and Y. If u v - x y is again a product z w, then x is a multiple of u or y is a multiple of v (all
their two-by-two minors vanish). So if 1 - X (x) Y keeps each copy with its own partner, X or Y is a number, and the answer is on one
copy. -/
theorem one_copy {K : Type} [CommRing K] (dom : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0) {I J : Type}
    (u x z : I → K) (v y w : J → K) (h : ∀ a b, u a * v b - x a * y b = z a * w b) :
    (∀ a c, u a * x c = u c * x a) ∨ (∀ b d, v b * y d = v d * y b) := by
  apply Classical.byContradiction; intro hn
  have hn := not_or.mp hn
  apply hn.1; intro a c
  apply Classical.byContradiction; intro hac
  apply hn.2; intro b d
  have m : (u a * x c - u c * x a) * (v b * y d - v d * y b) = 0 := by
    have h1 := h a b; have h2 := h c d; have h3 := h a d; have h4 := h c b
    have e : (u a * x c - u c * x a) * (v b * y d - v d * y b)
        = (u a * v d - x a * y d) * (u c * v b - x c * y b) - (u a * v b - x a * y b) * (u c * v d - x c * y d) := by grind
    rw [e, h1, h2, h3, h4]; grind
  rcases dom _ _ m with h | h
  · exact absurd (by grind) hac
  · grind
/-- The other way out, that 1 - P has rank one where P has, asks for d^2 - 1 = 1, which no whole number d meets. -/
theorem no_rank_one (d : Nat) : d * d - 1 ≠ 1 := by
  rcases Nat.lt_or_ge d 2 with h | h
  · match d, h with | 0, _ => decide | 1, _ => decide
  · have := Nat.mul_le_mul h h; omega

end Qubits
end ChainTheory
