import ChainTheory.Rules

/- ChainTheory.Weights: Part S, weights, sure measurements, finds, and the plateau in counts.
   Checks Sec. S6 (Histories), Sec. S20 (Quarks), Sec. S27 (Gravity), and Sec. S33 (Inflation). -/

set_option autoImplicit false

namespace ChainTheory
namespace Rules

open Lean.Grind

/-! ## One pair more (Lemma "One pair more"): an unlike weight would record bits -/

/-- Bernoulli's inequality for integers, (P + D)^(k+1) >= P^k (P + (k+1) D). -/
theorem bernoulli (P D : Int) (hP : 0 ≤ P) (hS : 0 ≤ P + D) : ∀ k : Nat,
    P ^ k * (P + (k + 1) * D) ≤ (P + D) ^ (k + 1)
  | 0 => by simp [Int.pow_succ]
  | k + 1 => by
    have ih := bernoulli P D hP hS k
    have h1 := Int.mul_le_mul_of_nonneg_left ih hS
    have h2 : 0 ≤ P ^ k * ((k + 1) * (D * D)) :=
      Int.mul_nonneg (Int.pow_nonneg hP) (Int.mul_nonneg (by omega) (by rcases Int.le_total 0 D with h | h
                                                                        · exact Int.mul_nonneg h h
                                                                        · exact Int.mul_nonneg_of_nonpos_of_nonpos h h))
    have e1 : (P + D) ^ (k + 1 + 1) = (P + D) * (P + D) ^ (k + 1) := by rw [Int.pow_succ]; grind
    have e2 : P ^ (k + 1) = P ^ k * P := Int.pow_succ ..
    rw [e1, e2]; push_cast; grind

/-- It is strict from the square on, where P is above zero and D is not zero. -/
theorem bernoulli_strict (P D : Int) (hP : 0 < P) (hS : 0 ≤ P + D) (hD : D ≠ 0) (k : Nat) :
    P ^ (k + 1) * (P + (k + 2) * D) < (P + D) ^ (k + 2) := by
  have ih := bernoulli P D (by omega) hS k
  have h1 := Int.mul_le_mul_of_nonneg_left ih hS
  have hDD : 0 < D * D := by
    rcases Int.lt_or_gt_of_ne hD with h | h
    · exact Int.mul_pos_of_neg_of_neg h h
    · exact Int.mul_pos h h
  have h2 : 0 < P ^ k * ((k + 1) * (D * D)) := Int.mul_pos (Int.pow_pos hP) (Int.mul_pos (by omega) hDD)
  have e1 : (P + D) ^ (k + 2) = (P + D) * (P + D) ^ (k + 1) := by rw [Int.pow_succ]; grind
  have e2 : P ^ (k + 1) = P ^ k * P := Int.pow_succ ..
  rw [e1, e2]; grind

/-- One number y more among M whose sum is S: M^M (S + y)^(M+1) against (M+1)^(M+1) S^M y. -/
theorem one_number_more (M : Nat) (S y : Int) (hM : 0 < M) (hS : 0 < S) (hy : 0 ≤ y) :
    ((M : Int) + 1) ^ (M + 1) * (S ^ M * y) ≤ (M : Int) ^ M * (S + y) ^ (M + 1)
    ∧ ((M : Int) * y ≠ S → ((M : Int) + 1) ^ (M + 1) * (S ^ M * y) < (M : Int) ^ M * (S + y) ^ (M + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have hMp : (0 : Int) < ((m + 1 : Nat) : Int) := by omega
  generalize hMi : ((m + 1 : Nat) : Int) = Mi at *
  have hP : 0 < (Mi + 1) * S := Int.mul_pos (by omega) hS
  have hsum : (Mi + 1) * S + (Mi * y - S) = Mi * (S + y) := by grind
  have hnn : 0 ≤ (Mi + 1) * S + (Mi * y - S) := by rw [hsum]; exact Int.mul_nonneg (by omega) (by omega)
  have hk : ((m : Int) + 1) = Mi := by omega
  have e1 : ((Mi + 1) * S) ^ (m + 1) * ((Mi + 1) * S + ((m : Int) + 2) * (Mi * y - S))
      = Mi * ((Mi + 1) ^ (m + 1 + 1) * (S ^ (m + 1) * y)) := by
    have : ((m : Int) + 2) = Mi + 1 := by omega
    rw [this, Int.mul_pow, Int.pow_succ (Mi + 1) (m + 1)]; grind
  have e2 : (Mi * (S + y)) ^ (m + 2) = Mi * (Mi ^ (m + 1) * (S + y) ^ (m + 1 + 1)) := by
    rw [Int.mul_pow, Int.pow_succ Mi (m + 1)]; grind
  constructor
  · have h := bernoulli _ _ (by omega) hnn (m + 1)
    have h' : ((m + 1 : Nat) : Int) + 1 = (m : Int) + 2 := by omega
    rw [h', e1, show m + 1 + 1 = m + 2 from rfl, hsum, e2] at h
    exact Int.le_of_mul_le_mul_left h hMp
  · intro hne
    have h := bernoulli_strict _ _ hP hnn (by omega) m
    rw [e1, hsum, e2] at h
    exact Int.lt_of_mul_lt_mul_left h (by omega)

/-- The mean of n numbers x and m numbers y, unlike, is above their geometric mean. -/
theorem means (x y : Int) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) (n : Nat) (hn : 0 < n) : ∀ m : Nat,
    ((n + (m + 1) : Nat) : Int) ^ (n + (m + 1)) * (x ^ n * y ^ (m + 1)) < (n * x + ((m + 1 : Nat) : Int) * y) ^ (n + (m + 1))
  | 0 => by
    have hn' : (0 : Int) < (n : Int) := by omega
    have h := (one_number_more n (n * x) y hn (Int.mul_pos hn' hx) (by omega)).2
      (fun e => hxy (Int.eq_of_mul_eq_mul_left (by omega) e).symm)
    rw [Int.mul_pow] at h
    have h' : (n : Int) ^ n * (((n : Int) + 1) ^ (n + 1) * (x ^ n * y)) < (n : Int) ^ n * (n * x + y) ^ (n + 1) := by
      grind
    have h2 := Int.lt_of_mul_lt_mul_left h' (Int.le_of_lt (Int.pow_pos hn'))
    simpa [Int.pow_succ] using h2
  | m + 1 => by
    have ih := means x y hx hy hxy n hn m
    have hS : 0 < (n : Int) * x + ((m + 1 : Nat) : Int) * y :=
      Int.add_pos (Int.mul_pos (by omega) hx) (Int.mul_pos (by omega) hy)
    have h := (one_number_more (n + (m + 1)) _ y (by omega) hS (by omega)).1
    generalize hM : ((n + (m + 1) : Nat) : Int) = Mi at *
    have hMp : 0 < Mi := by omega
    have h1 := Int.mul_lt_mul_of_pos_right ih hy
    have h2 := Int.mul_lt_mul_of_pos_left h1
      (show (0 : Int) < (Mi + 1) ^ (n + (m + 1) + 1) from Int.pow_pos (by omega))
    have h3 := Int.lt_of_lt_of_le h2 h
    have e : ((n + (m + 1 + 1) : Nat) : Int) = Mi + 1 := by omega
    have e' : (n : Int) * x + ((m + 1 + 1 : Nat) : Int) * y = n * x + ((m + 1 : Nat) : Int) * y + y := by
      have : ((m + 1 + 1 : Nat) : Int) = ((m + 1 : Nat) : Int) + 1 := by omega
      rw [this]; grind
    rw [e, e', show n + (m + 1 + 1) = n + (m + 1) + 1 from rfl]
    have h4 : Mi ^ (n + (m + 1)) * ((Mi + 1) ^ (n + (m + 1) + 1) * (x ^ n * y ^ (m + 1 + 1)))
        < Mi ^ (n + (m + 1)) * (n * x + ((m + 1 : Nat) : Int) * y + y) ^ (n + (m + 1) + 1) := by
      rw [Int.pow_succ y (m + 1)]; grind
    exact Int.lt_of_mul_lt_mul_left h4 (Int.le_of_lt (Int.pow_pos hMp))

/-- Lemma "One pair more", its reason: with the chances p = a/(a+b) and 1 - p, each such place records 1 + p log2 p + (1-p)
log2 (1-p) bits. Taken (a+b) times and to the base two, that number is zero just when the two sides here agree; and
they agree just when a = b, so p is one half. -/
theorem no_bits_recorded (a b : Nat) (h : 0 < a + b) :
    2 ^ (a + b) * (a ^ a * b ^ b) = (a + b) ^ (a + b) ↔ a = b := by
  constructor
  · intro e
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rcases Nat.eq_zero_or_pos b with hb | hb
      · omega
      · exfalso
        have h1 := Nat.one_lt_two_pow (n := b) (by omega)
        have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (n := b) hb)
        simp at e; omega
    · rcases Nat.eq_zero_or_pos b with hb | hb
      · subst hb; exfalso
        have h1 := Nat.one_lt_two_pow (n := a) (by omega)
        have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (n := a) ha)
        simp at e; omega
      · apply Classical.byContradiction; intro hne
        obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
        have hs := means ((m + 1 : Nat) : Int) a (by omega) (by omega) (by omega) a ha m
        have e0 : (2 : Int) ^ (a + (m + 1)) * ((a : Int) ^ a * ((m + 1 : Nat) : Int) ^ (m + 1))
            = ((a + (m + 1) : Nat) : Int) ^ (a + (m + 1)) := by exact_mod_cast e
        have hl : (a : Int) * ((m + 1 : Nat) : Int) + ((m + 1 : Nat) : Int) * a = 2 * (a * ((m + 1 : Nat) : Int)) := by grind
        have e1 : (a : Int) ^ (a + (m + 1)) = (a : Int) ^ a * (a : Int) ^ (m + 1) := Int.pow_add ..
        have e2 : ((m + 1 : Nat) : Int) ^ (a + (m + 1)) = ((m + 1 : Nat) : Int) ^ a * ((m + 1 : Nat) : Int) ^ (m + 1) :=
          Int.pow_add ..
        rw [hl, ← e0, Int.mul_pow, Int.mul_pow, e1, e2] at hs
        exact Int.ne_of_lt hs (by ac_rfl)
  · intro e; subst e
    rw [show a + a = 2 * a by omega, Nat.mul_pow 2 a (2 * a), show a ^ (2 * a) = a ^ a * a ^ a by
      rw [← Nat.pow_add]; congr 1; omega]

/-! ## Only a sure measurement (Lemma "Only a sure measurement") -/

/-- A measurement of n full ticks side by side has the answers 0 .. 2^n - 1, equally likely. It fixes a thing if the chances
of the answers that say so (the list S) add up to a/b or more. -/
def fixes (a b n : Nat) (S : List Nat) : Prop := a * 2 ^ n ≤ b * S.length
/-- All answers but u. -/
def others (n u : Nat) : List Nat := (List.range (2 ^ n)).erase u

/-- Lemma "Only a sure measurement": let a measurement fix a thing once the chances add up to a/b, with one a/b for all
measurements. One of its answers comes, so not all can be fixed not to have come, at any n. Then a/b is one (or more, where
nothing is fixed). -/
theorem only_a_sure_measurement (a b : Nat) (hb : 0 < b)
    (comes : ∀ n, ∃ u, u < 2 ^ n ∧ ¬ fixes a b n (others n u)) : b ≤ a := by
  apply Classical.byContradiction; intro hab
  obtain ⟨u, hu, hn⟩ := comes b
  apply hn
  have hl : (others b u).length = 2 ^ b - 1 := by
    rw [others, List.length_erase_of_mem (List.mem_range.mpr hu), List.length_range]
  have h2 : b < 2 ^ b := Nat.lt_two_pow_self
  have h3 : a * 2 ^ b ≤ (b - 1) * 2 ^ b := Nat.mul_le_mul_right _ (by omega)
  have h4 : (b - 1) * 2 ^ b = b * 2 ^ b - 2 ^ b := by rw [Nat.sub_mul, Nat.one_mul]
  rw [fixes, hl, Nat.mul_sub, Nat.mul_one]; omega

/-- The case of 16 answers, four full ticks: with p* at 15/16 or below, each of the 16 would be fixed not to have come. -/
theorem sixteen_answers : (List.range 16).all (fun u => decide (15 * 2 ^ 4 ≤ 16 * (others 4 u).length)) = true := by
  decide +kernel

/-! ## What nothing gives (Lemma "What nothing gives" (i)) -/

variable {K : Type} [CommRing K]

/-- Lemma "What nothing gives" (i), its last step: (1 - p)(x - x0) = 0 leaves the least value x0 or a sure measurement. Where the
measurement is not sure and x is not the least, the two histories do not fit, which is the lemma's reasoned step. -/
theorem least_or_sure (dom : ∀ x y : K, x * y = 0 → x = 0 ∨ y = 0) (p x x0 : K) (h : (1 - p) * (x - x0) = 0) :
    p = 1 ∨ x = x0 := by
  rcases dom _ _ h with h | h
  · left; grind
  · right; grind

/-! ## Finds (Lemma "Finds") and outcomes at an off-diagonal entry (Lemma "Outcomes at an off-diagonal entry") -/

/-- Lemma "Finds" (i): a state that every change of basis keeps, where the changes take each find into any other, has all n finds at one
amplitude c, and n c^2 = 1 for a state of norm one (real amplitudes, one phase). -/
theorem finds_alike (n : Nat) (c : Fin n → K) (G : (Fin n → Fin n) → Prop) (keeps : ∀ g, G g → ∀ f, c (g f) = c f)
    (any : ∀ f f', ∃ g, G g ∧ g f = f') (norm : sum n (fun f => c f * c f) = 1) (f0 : Fin n) :
    (∀ f, c f = c f0) ∧ num n * (c f0 * c f0) = 1 := by
  have h : ∀ f, c f = c f0 := by
    intro f; obtain ⟨g, hg, e⟩ := any f0 f; rw [← e, keeps g hg]
  refine ⟨h, ?_⟩
  rw [← sum_const, ← norm]; exact sum_congr fun f => by rw [h f]

/-- Lemma "Finds" (ii): an entry e for every find of the one network with every find of the other, each network in its one state
(amplitudes a and a' with n a^2 = 1, n' a'^2 = 1), is q e, where the square of q is n n'. -/
theorem finds_entry (n n' : Nat) (a a' e : K) (h : num n * (a * a) = 1) (h' : num n' * (a' * a') = 1) :
    ∃ q, sum n (fun _ => sum n' (fun _ => a * a' * e)) = q * e ∧ q * q = num n * num n' := by
  refine ⟨num n * num n' * (a * a'), ?_, ?_⟩
  · simp only [sum_const]; grind
  · have : num n * num n' * (a * a') * (num n * num n' * (a * a'))
      = num n * num n' * ((num n * (a * a)) * (num n' * (a' * a'))) := by grind
    rw [this, h, h']; grind

/-- Lemma "Finds" (iii): an entry of a network with itself that keeps each find at the worth x and exchanges its two ends (any map t of the
finds) at the worth y is x + y in the one state; with the exchange recorded, y = 0 and it is x. The number n enters neither. -/
theorem finds_itself (n : Nat) (a x y : K) (t : Fin n → Fin n) (h : num n * (a * a) = 1) :
    sum n (fun f => sum n fun g => a * a * ((if g = f then x else 0) + (if g = t f then y else 0))) = x + y := by
  have e : ∀ f, sum n (fun g => a * a * ((if g = f then x else 0) + (if g = t f then y else 0))) = a * a * (x + y) := by
    intro f; rw [sum_mul, sum_add, sum_one _ f _ (fun i hi => by simp [hi]), sum_one _ (t f) _ (fun i hi => by simp [hi])]
    simp
  rw [sum_congr e, sum_const]; grind

/-- Lemma "Outcomes at an off-diagonal entry": let the answers of the one network's measurements add up to the state (sum of A u = Omega),
and those of the other's (sum of B u' = Omega). With each kept answer brought to norm one (a a p = 1, a' a' p' = 1), the overlaps add up to
q = a a' with q^2 p p' = 1, so to 1/sqrt(p p'), whatever ties the two. (`Ob`, `Ab` hold the bras.) -/
theorem step_answers (N m m' : Nat) (O Ob : Fin N → K) (Ab : Fin m → Fin N → K) (B : Fin m' → Fin N → K)
    (hA : ∀ i, sum m (fun u => Ab u i) = Ob i) (hB : ∀ i, sum m' (fun u => B u i) = O i)
    (norm : sum N (fun i => Ob i * O i) = 1) (a a' p p' : K) (ha : a * a * p = 1) (ha' : a' * a' * p' = 1) :
    sum m (fun u => sum m' fun u' => a * a' * sum N fun i => Ab u i * B u' i) = a * a'
      ∧ (a * a') * (a * a') * (p * p') = 1 := by
  constructor
  · have h1 : ∀ u, sum m' (fun u' => a * a' * sum N fun i => Ab u i * B u' i) = a * a' * sum N fun i => Ab u i * O i := by
      intro u; rw [sum_mul, sum_comm]; congr 1
      exact sum_congr fun i => by rw [sum_mul, hB]
    rw [sum_congr h1, sum_mul, sum_comm]
    have h2 : ∀ i, sum m (fun u => Ab u i * O i) = Ob i * O i := by
      intro i
      have : ∀ u, Ab u i * O i = O i * Ab u i := fun u => by grind
      rw [sum_congr this, sum_mul, hA]; grind
    rw [sum_congr h2, norm]; grind
  · have : (a * a') * (a * a') * (p * p') = (a * a * p) * (a' * a' * p') := by grind
    rw [this, ha, ha']; grind

/-! ## The plateau in counts (Lemma "The plateau in counts") -/

/-- What single swaps bring: e1 at a quantum that is recorded, e0 at one that is not, over the j quanta of the wave; k of them, in any
places, are recorded. `c` is what the swaps on two quanta bring, which only exchange them. -/
def energy (j : Nat) (recorded : Fin j → Bool) (e0 e1 c : K) : K := sum j (fun i => if recorded i then e1 else e0) + c
def recordedCount (j : Nat) (recorded : Fin j → Bool) : K := sum j fun i => if recorded i then 1 else 0

/-- Lemma "The plateau in counts": with the energy V0 where none is recorded and none where all are, j E = V0 (j - k) at every k. -/
theorem share_out (j : Nat) (recorded : Fin j → Bool) (e0 e1 c V0 : K)
    (none_recorded : energy j (fun _ => false) e0 e1 c = V0) (all_recorded : energy j (fun _ => true) e0 e1 c = 0) :
    num j * energy j recorded e0 e1 c = V0 * (num j - recordedCount j recorded) := by
  have h0 : num j * e0 + c = V0 := by rw [← none_recorded]; simp [energy, sum_const]
  have h1 : num j * e1 + c = 0 := by rw [← all_recorded]; simp [energy, sum_const]
  have h2 : energy j recorded e0 e1 c = recordedCount j recorded * (e1 - e0) + num j * e0 + c := by
    unfold energy recordedCount
    have : ∀ i, (if recorded i then e1 else e0) = (e1 - e0) * (if recorded i then 1 else 0) + e0 := by
      intro i; cases recorded i <;> simp <;> grind
    rw [sum_congr this, sum_add, sum_mul, sum_const]; grind
  rw [h2]; grind

/-- The clause `a swap that takes two of them only exchanges them` is needed: if a swap on two recorded quanta brought something of its own,
w for each such pair, the ends j = 2, V0 and 0 would be met and the middle would not. -/
theorem share_out_needs_exchange : ∃ E : Nat → Int, E 0 = 2 ∧ E 2 = 0 ∧ 2 * E 1 ≠ 2 * (2 - 1) :=
  ⟨fun k => 2 - 2 * (k * (k - 1) / 2 : Nat), by decide, by decide, by decide⟩

end Rules
end ChainTheory
