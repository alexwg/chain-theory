import ChainTheory.Rules

/- ChainTheory.Pairs: Part S, swaps find pairs: the full pairs of any two ends are complete.
   Checks Sec. S3 (Events, Lemma "Swaps find pairs") and the count of Sec. S1 (Postulate, Lemma "What one swap finds"). -/

set_option autoImplicit false

namespace ChainTheory
namespace Pairs

open Lean.Grind
open Rules (sum sum_zero sum_add sum_mul sum_congr sum_comm sum_const sum_one num)

/-! ## The full pairs of two ends -/

/-!
Two ends have n and m levels, n at most m. A swap distinguishes n m pairs, one for each phase k and each shift s: the level j of
the first end goes with the level `shift s j` of the second, at the amplitude u k j. What is used of the phases is that two
different levels are distinguished by them (`Phases`), as by u k j = e^(2 pi i k j/n), and of the shifts that just one of them
takes a level to a given one (`Shifts`), as j + s modulo m does (`cyclic_shifts`). All holds over any commutative ring, the
complex numbers among them, with the conjugate amplitudes entered as `ub`.
-/

section
variable {K : Type} [CommRing K] {n m : Nat}

/-- The amplitude of the pair (k, s) at the levels j and x. -/
def pair (u : Fin n → Fin n → K) (shift : Fin m → Fin n → Fin m) (k : Fin n) (s : Fin m) (j : Fin n) (x : Fin m) : K :=
  if shift s j = x then u k j else 0

def Phases (u ub : Fin n → Fin n → K) : Prop :=
  (∀ k j, u k j * ub k j = 1) ∧ ∀ j j', sum n (fun k => u k j * ub k j') = if j = j' then num n else 0
def Shifts (shift : Fin m → Fin n → Fin m) : Prop :=
  (∀ s j j', shift s j = shift s j' → j = j') ∧ ∀ j x, ∃ s0, ∀ s, shift s j = x ↔ s = s0

theorem sum_none (l : Nat) {f : Fin l → K} (h : ∀ i, f i = 0) : sum l f = 0 := by
  rw [sum_congr h]; exact sum_zero l

/-- Each is a full pair: with the second end left unmeasured, the first is in each of its n levels alike, at no other order. -/
theorem full {u ub : Fin n → Fin n → K} {shift : Fin m → Fin n → Fin m} (hu : Phases u ub) (hs : Shifts shift)
    (k : Fin n) (s : Fin m) (j j' : Fin n) :
    sum m (fun x => pair u shift k s j x * pair ub shift k s j' x) = if j = j' then 1 else 0 := by
  by_cases e : j = j'
  · subst e
    rw [sum_one m (shift s j)]
    · simp only [pair, ite_true]; exact hu.1 k j
    · intro x hx
      have : ¬ shift s j = x := fun h => hx h.symm
      simp only [pair, ite_eq_right this]; grind
  · rw [ite_eq_right e]
    refine sum_none m fun x => ?_
    by_cases a : shift s j = x
    · have b : ¬ shift s j' = x := fun b => e (hs.1 s j j' (a.trans b.symm))
      simp only [pair, ite_eq_right b]; grind
    · simp only [pair, ite_eq_right a]; grind

/-- LEMMA "Swaps find pairs" (i): the n m full pairs of two ends add up to the identity on the two ends (n times it, since each
has the norm n here). So a swap always finds one of them, whatever the ends belong to. -/
theorem complete {u ub : Fin n → Fin n → K} {shift : Fin m → Fin n → Fin m} (hu : Phases u ub) (hs : Shifts shift)
    (j : Fin n) (x : Fin m) (j' : Fin n) (x' : Fin m) :
    sum n (fun k => sum m fun s => pair u shift k s j x * pair ub shift k s j' x') =
      if j = j' ∧ x = x' then num n else 0 := by
  have swap : sum n (fun k => sum m fun s => pair u shift k s j x * pair ub shift k s j' x') =
      sum m (fun s => if shift s j = x ∧ shift s j' = x' then (if j = j' then num n else 0) else 0) := by
    rw [sum_comm]
    refine sum_congr fun s => ?_
    by_cases a : shift s j = x
    · by_cases b : shift s j' = x'
      · rw [ite_eq_left ⟨a, b⟩, ← hu.2 j j']
        refine sum_congr fun k => ?_
        simp only [pair, ite_eq_left a, ite_eq_left b]
      · rw [ite_eq_right fun h => b h.2]
        exact sum_none n fun k => by simp only [pair, ite_eq_right b]; grind
    · rw [ite_eq_right fun h => a h.1]
      exact sum_none n fun k => by simp only [pair, ite_eq_right a]; grind
  rw [swap]
  by_cases e : j = j'
  · subst e
    by_cases f : x = x'
    · subst f
      obtain ⟨s0, h0⟩ := hs.2 j x
      rw [sum_one m s0]
      · rw [ite_eq_left ⟨(h0 s0).mpr rfl, (h0 s0).mpr rfl⟩, ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩]
      · intro s hne
        rw [ite_eq_right fun h => hne ((h0 s).mp h.1)]
    · have R : (if j = j ∧ x = x' then num n else (0 : K)) = 0 := ite_eq_right fun h => f h.2
      rw [R]
      refine sum_none m fun s => ?_
      have r : ¬ (shift s j = x ∧ shift s j = x') := fun h => f (h.1.symm.trans h.2)
      rw [ite_eq_right r]
  · have R : (if j = j' ∧ x = x' then num n else (0 : K)) = 0 := ite_eq_right fun h => e h.1
    rw [R]
    refine sum_none m fun s => ?_
    by_cases c : shift s j = x ∧ shift s j' = x'
    · rw [ite_eq_left c, ite_eq_right e]
    · rw [ite_eq_right c]

/-- So the chances of all that a swap can find add up to one (n times it), for every state psi of the two ends, whatever they are
tied to: the entries of psi can lie in any commutative ring. -/
theorem chances_add_up {u ub : Fin n → Fin n → K} {shift : Fin m → Fin n → Fin m} (hu : Phases u ub) (hs : Shifts shift)
    (psi psib : Fin n → Fin m → K) :
    sum n (fun j => sum m fun x => sum n fun j' => sum m fun x' =>
      psi j x * psib j' x' * sum n (fun k => sum m fun s => pair u shift k s j x * pair ub shift k s j' x')) =
    num n * sum n (fun j => sum m fun x => psi j x * psib j x) := by
  rw [← sum_mul]
  refine sum_congr fun j => ?_
  rw [← sum_mul]
  refine sum_congr fun x => ?_
  rw [sum_one n j]
  · rw [sum_one m x]
    · rw [complete hu hs, ite_eq_left ⟨rfl, rfl⟩]; grind
    · intro x' h
      rw [complete hu hs, ite_eq_right fun e => h e.2.symm]; grind
  · intro j' h
    refine sum_none m fun x' => ?_
    rw [complete hu hs, ite_eq_right fun e => h e.1.symm]; grind

/-- The next two ends in the same way: what is found at two pairs of ends together adds up as the product of the two sums. -/
theorem two_places (a b : Nat) (F : Fin a → K) (G : Fin b → K) :
    sum a (fun i => sum b fun l => F i * G l) = sum a F * sum b G := by
  rw [show sum a F * sum b G = sum b G * sum a F by grind, ← sum_mul]
  refine sum_congr fun i => ?_
  rw [sum_mul]; grind
end

/-- The shifts j + s modulo m, for n levels in m: no two levels go to one, and just one shift takes a level to a given one. -/
theorem cyclic_shifts (n m : Nat) (h : n ≤ m) :
    Shifts (n := n) (m := m) fun s j => ⟨(j.val + s.val) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt)⟩ := by
  refine ⟨fun s j j' e => ?_, fun j x => ⟨⟨(x.val + (m - j.val)) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩, fun s => ?_⟩⟩
  · have e := congrArg Fin.val e
    simp only at e
    have a := j.isLt; have b := j'.isLt; have c := s.isLt
    apply Fin.ext
    rw [Nat.mod_def, Nat.mod_def] at e
    by_cases p : j.val + s.val < m <;> by_cases q : j'.val + s.val < m
    · rw [Nat.div_eq_of_lt p, Nat.div_eq_of_lt q] at e; omega
    · rw [Nat.div_eq_of_lt p, Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)] at e; omega
    · rw [Nat.div_eq_of_lt q, Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)] at e; omega
    · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega), Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)] at e; omega
  · have a := j.isLt; have b := x.isLt; have c := s.isLt
    rw [Fin.ext_iff, Fin.ext_iff]
    simp only
    constructor
    · intro e
      rw [← e]
      by_cases p : j.val + s.val < m
      · rw [Nat.mod_eq_of_lt p, show j.val + s.val + (m - j.val) = s.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt c]
      · rw [Nat.mod_eq_sub_mod (show m ≤ j.val + s.val by omega), Nat.mod_eq_of_lt (show j.val + s.val - m < m by omega),
          show j.val + s.val - m + (m - j.val) = s.val by omega, Nat.mod_eq_of_lt c]
    · intro e
      rw [e]
      by_cases p : x.val < j.val
      · rw [Nat.mod_eq_of_lt (show x.val + (m - j.val) < m by omega), show j.val + (x.val + (m - j.val)) = x.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt b]
      · rw [show x.val + (m - j.val) = (x.val - j.val) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show x.val - j.val < m by omega), show j.val + (x.val - j.val) = x.val by omega, Nat.mod_eq_of_lt b]

/-- The number of the pairs that a swap distinguishes: 4, 6, 8, 9, 12, and 16 for the types that the paper uses (Lemma "What one
swap finds"). -/
theorem pairs_distinguished : [(2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4)].map (fun t : Nat × Nat => t.1 * t.2) =
    [4, 6, 8, 9, 12, 16] := by decide

/-- A pair brings two ends, and a swap leaves as many as it takes (Part C's `length_swap`); so with an even number of ends none is
left over, and with an odd number one is (clause (iii)). -/
theorem one_left_over (ends : Nat) : ∃ pairs, ends = 2 * pairs ∨ ends = 2 * pairs + 1 := ⟨ends / 2, by omega⟩

end Pairs
end ChainTheory
