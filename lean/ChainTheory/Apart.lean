import ChainTheory.Means
import ChainTheory.Even

/- ChainTheory.Apart: Part S, places that a swap could tell apart, two docks alike at rest, parts that share nothing, and parts that are alike.
   Checks Sec. S2 (States, Lemmas "What a found pair leaves open" and "Alike at rest") and Sec. S6 (Histories, Lemmas "Alike" and "Together or apart"). -/

set_option autoImplicit false

namespace ChainTheory
namespace Apart

open Lean.Grind
open Rules (sum sum_zero sum_mul sum_congr sum_const sum_one sum_two sum_add sum_comm num Frame Numbers phase exch tr2 phase_frame exch_frame)

/-! ## Places apart (Lemma "What a found pair leaves open") -/

section
variable {K : Type} [CommRing K]

theorem mul_sum (n : Nat) (c : K) (f : Fin n → K) : sum n f * c = sum n fun i => f i * c := by
  rw [show sum n f * c = c * sum n f by grind, ← sum_mul]; exact sum_congr fun i => by grind
/-- Two changes of basis after each other are a change of basis. -/
theorem frame_mul (bar : K → K) (b0 : bar 0 = 0) (ba : ∀ a b, bar (a + b) = bar a + bar b) (bm : ∀ a b, bar (a * b) = bar a * bar b)
    {d : Nat} (U V : Fin d → Fin d → K) (hU : Frame bar U) (hV : Frame bar V) : Frame bar fun p q => sum d fun k => U p k * V k q := by
  have bs : ∀ (k : Nat) (h : Fin k → K), bar (sum k h) = sum k fun i => bar (h i) := fun k => by
    induction k with
    | zero => intro h; exact b0
    | succ k ih => intro h; simp only [sum]; rw [ba, ih]
  -- one half of the two, for any two matrices whose rows are orthogonal and of size one
  have half : ∀ U V : Fin d → Fin d → K, (∀ p q, sum d (fun x => U p x * bar (U q x)) = if p = q then 1 else 0) →
      (∀ p q, sum d (fun x => V p x * bar (V q x)) = if p = q then 1 else 0) →
      ∀ p q, sum d (fun x => sum d (fun k => U p k * V k x) * bar (sum d fun k => U q k * V k x)) = if p = q then 1 else 0 := by
    intro U V hU hV p q
    have e : ∀ x, sum d (fun k => U p k * V k x) * bar (sum d fun k => U q k * V k x)
        = sum d fun k => sum d fun l => U p k * bar (U q l) * (V k x * bar (V l x)) := fun x => by
      rw [bs, mul_sum]; refine sum_congr fun k => ?_
      rw [← sum_mul]; exact sum_congr fun l => by rw [bm]; grind
    rw [sum_congr e, sum_comm, ← hU p q]
    refine sum_congr fun k => ?_
    rw [sum_comm, sum_one _ k]
    · rw [sum_mul, hV]; simp; grind
    · intro l hl; have : k ≠ l := fun e => hl e.symm
      rw [sum_mul, hV]; simp [this]; grind
  refine ⟨half U V hU.1 hV.1, fun p q => ?_⟩
  have h := half (fun a b => V b a) (fun a b => U b a) hV.2 hU.2 p q
  rw [← h]; refine sum_congr fun x => ?_
  congr 1
  · exact sum_congr fun k => by grind
  · congr 1; exact sum_congr fun k => by grind

/-- LEMMA "What a found pair leaves open" (i): let A i j be the overlap of the direction i of one place of a pair with the direction j of
another. If a swap could tell the pair at the one from the pair at the other, whatever the names U at the other are, so that no overlap sum
A i j U j i is left for any change of basis U, then each direction of the one is orthogonal to each of the other. (Here for r = n + 2
directions.) -/
theorem places_apart (N : Numbers K) (dom : ∀ x : K, 2 * x = 0 → x = 0) (ba : ∀ a b, N.bar (a + b) = N.bar a + N.bar b)
    (bm : ∀ a b, N.bar (a * b) = N.bar a * N.bar b) {n : Nat} (A : Fin (n + 2) → Fin (n + 2) → K)
    (told : ∀ U, Frame N.bar U → sum _ (fun i => sum _ fun j => A i j * U j i) = 0) : ∀ i j, A i j = 0 := by
  have hII := N.II
  -- the overlap with a phase on one level after an exchange of two
  have diag : ∀ a, A a a = 0 := by
    have one : Frame N.bar (fun p q : Fin (n + 2) => if p = q then (1 : K) else 0) := by
      have f := exch_frame N (0 : Fin (n + 2)) 0
      have t : ∀ x : Fin (n + 2), tr2 0 0 x = x := fun x => by simp only [tr2]; split <;> simp_all
      have e : (exch 0 0 : Fin (n + 2) → Fin (n + 2) → K) = fun p q => if p = q then 1 else 0 := by funext p q; simp [exch, t]
      rwa [e] at f
    have t := told _ one
    intro a
    have p := told _ (phase_frame N a)
    have e : sum _ (fun i => sum _ fun j => A i j * phase N a j i)
        = sum _ (fun i => sum _ fun j => A i j * if j = i then 1 else 0) + (N.I - 1) * A a a := by
      have f : ∀ i, sum _ (fun j => A i j * phase N a j i) = sum _ (fun j => A i j * if j = i then 1 else 0) + (if i = a then (N.I - 1) * A a a else 0) := fun i => by
        rw [sum_one _ i _ (fun j hj => by simp [phase, hj]; grind), sum_one _ i _ (fun j hj => by simp [hj]; grind)]
        by_cases h : i = a
        · subst h; simp [phase]; grind
        · simp [phase, h]; grind
      rw [sum_congr f, sum_add, sum_one _ a (fun i => if i = a then (N.I - 1) * A a a else 0) (fun i hi => by simp [hi])]; simp
    rw [e, t] at p
    exact dom _ (by grind)
  intro x y
  by_cases h : x = y
  · rw [h]; exact diag y
  · have yx : y ≠ x := fun e => h e.symm
    have ex : tr2 x y x = y := by simp [tr2]
    have ey : tr2 x y y = x := by simp only [tr2]; split <;> simp_all
    have eo : ∀ i, i ≠ x → i ≠ y → tr2 x y i = i := fun i h1 h2 => by simp [tr2, h1, h2]
    have a := told _ (exch_frame N x y)
    have b := told _ (frame_mul N.bar N.bar0 ba bm _ _ (phase_frame N y) (exch_frame N x y))
    have ea : sum _ (fun i => sum _ fun j => A i j * exch x y j i) = A x y + A y x := by
      rw [sum_two _ x y h]
      · rw [sum_one _ y, sum_one _ x]
        · simp [exch, ex, ey]; grind
        · intro j hj; simp [exch, ey, hj]; grind
        · intro j hj; simp [exch, ex, hj]; grind
      · intro i h1 h2; rw [sum_one _ i]
        · rw [diag]; grind
        · intro j hj; simp [exch, eo i h1 h2, hj]; grind
    have eb : sum _ (fun i => sum _ fun j => A i j * sum _ fun k => phase N y j k * exch x y k i) = N.I * A x y + A y x := by
      have g : ∀ i j, sum _ (fun k => phase N y j k * exch x y k i) = (if j = y then N.I else 1) * exch x y j i := fun i j => by
        rw [sum_one _ j]
        · simp [phase]
        · intro k hk; have : j ≠ k := fun e => hk e.symm
          simp [phase, this]; grind
      rw [sum_congr fun i => sum_congr fun j => by rw [g i j], sum_two _ x y h]
      · rw [sum_one _ y, sum_one _ x]
        · simp [exch, ex, ey, h]; grind
        · intro j hj; simp [exch, ey, hj]; grind
        · intro j hj; simp [exch, ex, hj]; grind
      · intro i h1 h2; rw [sum_one _ i]
        · rw [diag]; grind
        · intro j hj; simp [exch, eo i h1 h2, hj]; grind
    rw [ea] at a; rw [eb] at b
    exact dom _ (by grind)
end

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem num_le_of (a b : Nat) (h : (num a : K) ≤ num b) : a ≤ b := by
  have pos : ∀ n : Nat, (0 : K) ≤ num n := fun n => by
    induction n with
    | zero => simp only [num]; grind
    | succ n ih => have : (0 : K) < 1 := OrderedRing.zero_lt_one
                   simp only [num]; grind
  have split : ∀ a c : Nat, (num (a + c) : K) = num a + num c := fun a c => by
    induction c with
    | zero => simp only [num, Nat.add_zero]; grind
    | succ c ih => rw [← Nat.add_assoc]; simp only [num]; rw [ih]; grind
  refine Nat.le_of_not_lt fun l => ?_
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt l
  have e : (num (b + c + 1) : K) = num b + num c + 1 := by rw [show b + c + 1 = b + (c + 1) by omega, split]; simp only [num]; grind
  have := pos c
  have : (0 : K) < 1 := OrderedRing.zero_lt_one
  rw [e] at h; grind
/-- (i), its last clause: directions that are orthogonal and of size one are no more than the levels. (With real entries: r directions
among d complex ones are 2 r among 2 d real ones.) Two places apart hold 2 r such directions among d, so there are such places only for d
from 2 r on. -/
theorem no_more_than_levels (m d : Nat) (E : Fin m → Fin d → K) (h : ∀ i j, sum d (fun k => E i k * E j k) = if i = j then 1 else 0) : m ≤ d := by
  refine num_le_of (K := K) m d ?_
  let P : Fin d → Fin d → K := fun k l => sum m fun i => E i k * E i l
  have tr : sum d (fun k => P k k) = num m := by
    simp only [P]; rw [sum_comm, sum_congr (g := fun _ => 1) (fun i => by rw [h]; simp), sum_const]; grind
  have sq : sum d (fun k => sum d fun l => P k l * P k l) = num m := by
    have e : ∀ k l, P k l * P k l = sum m fun i => sum m fun j => (E i k * E j k) * (E i l * E j l) := fun k l => by
      simp only [P]; rw [mul_sum]; refine sum_congr fun i => ?_
      rw [← sum_mul]; exact sum_congr fun j => by grind
    have f : ∀ k, sum d (fun l => P k l * P k l) = sum m fun i => E i k * E i k := fun k => by
      rw [sum_congr (e k), sum_comm]; refine sum_congr fun i => ?_
      rw [sum_comm, sum_one _ i]
      · rw [sum_mul, h]; simp; grind
      · intro j hj; have : i ≠ j := fun e => hj e.symm
        rw [sum_mul, h]; simp [this]; grind
    rw [sum_congr f, sum_comm, sum_congr (g := fun _ => 1) (fun i => by rw [h]; simp), sum_const]; grind
  have rest : 0 ≤ sum d fun k => sum d fun l => ((if k = l then 1 else 0) - P k l) * ((if k = l then 1 else 0) - P k l) :=
    Means.sum_nonneg d _ fun k => Means.sum_nonneg d _ fun l => Means.square_nonneg _
  have e : ∀ k, sum d (fun l => ((if k = l then 1 else 0) - P k l) * ((if k = l then 1 else 0) - P k l))
      = 1 + (-2) * P k k + sum d fun l => P k l * P k l := fun k => by
    rw [sum_congr (g := fun l => (if l = k then 1 + (-2) * P k k else 0) + P k l * P k l) fun l => by
      by_cases c : k = l
      · subst c; simp; grind
      · have c' : l ≠ k := fun e => c e.symm
        simp [c, c']; grind, sum_add, sum_one _ k _ (fun l hl => by simp [hl])]
    simp
  rw [sum_congr e, sum_add, sum_add, sum_const, sum_mul, tr, sq] at rest
  grind
end
/-- (iii): what is left open of a found pair of r directions on a link with a larger end of d levels: one way if there is no place apart,
else all r d. For a qubit to a qubit, a qutrit, and a ququart, these are 1, 1, and 8. -/
def leftOpen (r d : Nat) : Nat := if d < 2 * r then 1 else r * d
theorem left_open : [2, 3, 4].map (leftOpen 2) = [1, 1, 8] := by decide +kernel

/-! ## Two docks alike at rest (Lemma "Alike at rest") -/

section
variable {K : Type} [CommRing K]

def after {a b c : Nat} (A : Fin a → Fin b → K) (B : Fin b → Fin c → K) : Fin a → Fin c → K := fun i j => sum b fun k => A i k * B k j
theorem after_assoc {a b c d : Nat} (A : Fin a → Fin b → K) (B : Fin b → Fin c → K) (D : Fin c → Fin d → K) :
    after (after A B) D = after A (after B D) := by
  funext i j; unfold after
  rw [sum_congr fun k => (mul_sum b (D k j) _), sum_comm]
  refine sum_congr fun l => ?_
  rw [← sum_mul]; exact sum_congr fun k => by grind
def same (a : Nat) : Fin a → Fin a → K := fun i j => if i = j then 1 else 0
theorem after_same {a b : Nat} (A : Fin a → Fin b → K) : after A (same b) = A := by
  funext i j; unfold after same
  rw [sum_one _ j]
  · simp; grind
  · intro k hk; simp [hk]; grind
/-- LEMMA "Alike at rest": the matrix beta carries the block M onto the block M' by T and back by S, and it squares to one. If a group acts
by U on M and by U' on M' and commutes with the matrix beta, U' T = T U, then U' = T U S, one and the same T for all of the group, with S
its inverse: the two representations are equivalent. The two blocks are of one size. -/
theorem alike_at_rest {m m' : Nat} (T : Fin m' → Fin m → K) (S : Fin m → Fin m' → K) (ts : after T S = same m') (st : after S T = same m) :
    (∀ (U : Fin m → Fin m → K) (U' : Fin m' → Fin m' → K), after U' T = after T U → U' = after (after T U) S) ∧ num (K := K) m = num m' := by
  refine ⟨fun U U' h => ?_, ?_⟩
  · rw [← h, after_assoc, ts, after_same]
  · have size : ∀ a : Nat, sum a (fun i => same (K := K) a i i) = num a := fun a => by
      rw [sum_congr (g := fun _ => 1) (fun i => by simp [same]), sum_const]; grind
    rw [← size m, ← size m', ← st, ← ts]; unfold after
    rw [sum_comm]; exact sum_congr fun k => sum_congr fun i => by grind

/-! ## Parts that share nothing (Lemma "Together or apart") -/

/-- LEMMA "Together or apart" (ii): two parts that share nothing have a product for their state, r and r', for their change, and for what
a record holds of them, P and P'. The weight of the outcomes together is then the product of the two. -/
theorem apart {a b : Nat} (P r : Fin a → Fin a → K) (P' r' : Fin b → Fin b → K) :
    sum a (fun i => sum b fun i' => sum a fun j => sum b fun j' => (P i j * P' i' j') * (r j i * r' j' i'))
      = sum a (fun i => after P r i i) * sum b fun i' => after P' r' i' i' := by
  have e : ∀ i i', sum a (fun j => sum b fun j' => (P i j * P' i' j') * (r j i * r' j' i')) = after P r i i * after P' r' i' i' := fun i i' => by
    unfold after; rw [mul_sum]; refine sum_congr fun j => ?_
    rw [← sum_mul]; exact sum_congr fun j' => by grind
  rw [sum_congr fun i => sum_congr fun i' => e i i', mul_sum]
  exact sum_congr fun i => sum_mul b _ _
end

/-! ## Parts that are alike (Lemma "Alike") -/

/-- LEMMA "Alike" (ii): each of n parts has one of two values, and whether two parts are alike is a law, the same for every two of them. For
three parts or more, all are then alike. -/
theorem alike (n : Nat) (hn : 3 ≤ n) (v : Fin n → Bool) (law : Bool) (h : ∀ i j, i ≠ j → (v i == v j) = law) : ∀ i j, v i = v j := by
  have a := h ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
  have b := h ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff])
  have c := h ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp [Fin.ext_iff])
  have t : law = true := by
    revert a b c
    cases v ⟨0, by omega⟩ <;> cases v ⟨1, by omega⟩ <;> cases v ⟨2, by omega⟩ <;> cases law <;> simp
  intro i j
  by_cases e : i = j
  · rw [e]
  · have := h i j e
    rw [t] at this; exact eq_of_beq this
/-- Two parts alone may be unlike. -/
theorem two_parts : ∃ v : Fin 2 → Bool, (∀ i j, i ≠ j → (v i == v j) = false) ∧ v 0 ≠ v 1 := ⟨fun i => i == 0, by decide, by decide⟩

end Apart
end ChainTheory
