import ChainTheory.Algebra

/- ChainTheory.Balance: Part D, maximal balance: how the ends at a site pair.
   Checks Sec. S13 (Generations, Lemma "Balance"). -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part D. Maximal balance -/

/-!
Maximal balance as a lemma. A site of a body has k ket ends and b bra ends.
  (i)   In any pairing of its ends leaving at most one end unpaired, the like pairs (ket–ket or bra–bra) number at
        least ⌊|k − b|/2⌋, and some pairing attains it.                                           [general, omega]
  (ii)  A ket–bra pair carries none of the net number of open ends; a like pair carries ±2.   [both orientations, decide]
  (iii) The ends of a site go in pairs of a ket end with a bra end, leaving at most one, iff |k − b| ≤ 1.   [general]
  (iv)  At degree 3 this excludes a site of three like ends; a junction's three like ends (count ±3) close against
        three opposite string ends.                                                             [general, omega]
  (v)   One or two opposite ends do not close a junction.                                         [general, omega]
  A finite check: for every choice of the ends' orientations at a site of degree ≤ 6, the least number of like pairs over all
  pairings, enumerated explicitly, equals ⌊|k − b|/2⌋.                                          [decide +kernel]
What the lemma rests on, not formalized: the ends at every site of a body go in pairs, leaving at most one, each pair a contraction that the
site's phase leaves as it is.
-/

namespace Balance

/-- ⌊|k − b|/2⌋ -/
def gap (k b : Nat) : Nat := if k ≤ b then (b - k) / 2 else (k - b) / 2

/-- A pairing with `p` ket–bra pairs, `uk` kets and `ub` bras left unpaired; the rest in like pairs. -/
def likePairs (k b p uk ub : Nat) : Nat := (k - p - uk) / 2 + (b - p - ub) / 2

/-- The pairing is complete: what is left of each orientation after the ket–bra pairs and the unpaired end pairs up. -/
def Valid (k b p uk ub : Nat) : Prop :=
  p + uk ≤ k ∧ p + ub ≤ b ∧ uk + ub ≤ 1 ∧ (k - p - uk) % 2 = 0 ∧ (b - p - ub) % 2 = 0

/-! (i) -/
theorem pairing_bound (k b p uk ub : Nat) (h : Valid k b p uk ub) : gap k b ≤ likePairs k b p uk ub := by
  unfold Valid at h; unfold gap likePairs
  split <;> omega

theorem pairing_attained (k b : Nat) : ∃ p uk ub, Valid k b p uk ub ∧ likePairs k b p uk ub = gap k b := by
  unfold Valid likePairs gap
  by_cases hkb : k ≤ b
  · by_cases he : (b - k) % 2 = 0
    · exact ⟨k, 0, 0, by omega, by simp [hkb] <;> omega⟩
    · exact ⟨k, 0, 1, by omega, by simp [hkb] <;> omega⟩
  · by_cases he : (k - b) % 2 = 0
    · exact ⟨b, 0, 0, by omega, by simp [hkb] <;> omega⟩
    · exact ⟨b, 1, 0, by omega, by simp [hkb] <;> omega⟩

/-! (ii) -/
def endCount (t : Bool) : Int := if t then 1 else -1
def pairCount (t₁ t₂ : Bool) : Int := endCount t₁ + endCount t₂

theorem pair_phase (t₁ t₂ : Bool) :
    (pairCount t₁ t₂ = 0 ↔ t₁ ≠ t₂) ∧ (t₁ = t₂ → pairCount t₁ t₂ = 2 ∨ pairCount t₁ t₂ = -2) := by
  cases t₁ <;> cases t₂ <;> decide

/-! (iii) -/
theorem balance_iff (k b : Nat) :
    (∃ p uk ub, Valid k b p uk ub ∧ likePairs k b p uk ub = 0) ↔ (k ≤ b + 1 ∧ b ≤ k + 1) := by
  constructor
  · rintro ⟨p, uk, ub, hv, h0⟩
    have := pairing_bound k b p uk ub hv
    unfold gap at this; split at this <;> omega
  · intro h
    obtain ⟨p, uk, ub, hv, he⟩ := pairing_attained k b
    refine ⟨p, uk, ub, hv, ?_⟩
    rw [he]; unfold gap; split <;> omega

/-! (iv) and (v) -/
theorem degree_three (k b : Nat) (h : k + b = 3) :
    (k ≤ b + 1 ∧ b ≤ k + 1) ↔ ((k = 2 ∧ b = 1) ∨ (k = 1 ∧ b = 2)) := by omega

theorem junction_closes (n : Nat) (_h : n ≤ 3) : ((3 : Int) - n = 0 ↔ n = 3) := by omega

/-! The finite check: every pairing enumerated. -/
def minLikeF : Nat → List Bool → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | _ + 1, [_] => 0
  | fuel + 1, x :: rest =>
    let opts := (List.range rest.length).map fun i =>
      (if x == rest[i]! then 1 else 0) + minLikeF fuel (rest.eraseIdx i)
    let skip := if (rest.length + 1) % 2 == 1 then [minLikeF fuel rest] else []
    (opts ++ skip).foldl min 1000

def ok (l : List Bool) : Bool :=
  minLikeF 10 l == gap (l.countP (· == true)) (l.countP (· == false))

def lists6 : List (List Bool) := ((List.range 7).flatMap fun n =>
  ((List.range (2 ^ n)).map fun m => (List.range n).map fun i => (m / 2 ^ i) % 2 == 1))

theorem lists6_size : lists6.length = 127 := by decide +kernel

theorem finite_check : lists6.all ok = true := by decide +kernel

theorem main :
    (∀ k b p uk ub, Valid k b p uk ub → gap k b ≤ likePairs k b p uk ub) ∧
    (∀ k b, ∃ p uk ub, Valid k b p uk ub ∧ likePairs k b p uk ub = gap k b) ∧
    (∀ t₁ t₂, (pairCount t₁ t₂ = 0 ↔ t₁ ≠ t₂) ∧ (t₁ = t₂ → pairCount t₁ t₂ = 2 ∨ pairCount t₁ t₂ = -2)) ∧
    (∀ k b, (∃ p uk ub, Valid k b p uk ub ∧ likePairs k b p uk ub = 0) ↔ (k ≤ b + 1 ∧ b ≤ k + 1)) ∧
    (∀ k b, k + b = 3 → ((k ≤ b + 1 ∧ b ≤ k + 1) ↔ ((k = 2 ∧ b = 1) ∨ (k = 1 ∧ b = 2)))) ∧
    (∀ n : Nat, n ≤ 3 → ((3 : Int) - n = 0 ↔ n = 3)) ∧
    lists6.length = 127 ∧ lists6.all ok = true :=
  ⟨pairing_bound, pairing_attained, pair_phase, balance_iff, degree_three, junction_closes, lists6_size,
    finite_check⟩

end Balance

end ChainTheory
