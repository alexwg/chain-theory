import ChainTheory.LedgerRows

/- ChainTheory.Ledger: Part O, the input tables' sums.
   Checks Sec. S41 (Inputs) and Sec. S42 (Experiment, bits in and bits out). -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part O. The input tables' sums -/

/-!
What this part checks, in exact arithmetic on the rows of `LedgerRows`, which `make_ledger.py` writes from the files that
the paper's tables are printed from:
(O1) Each price is log2 of a number of answers, and the printed price is this logarithm to two decimals; so is what each
  step would cost as an assumption, and this is never less than its price.
(O2) The theory's total. A sum of logarithms is the logarithm of the product, and the product of all answers is
  3200 = 2^7 5^2, so the total is log2 3200, printed 11.64. Particles and gravity take log2 800, printed 9.64, and
  cosmology log2 4 = 2. Each row of the paper's table of inputs is the sum of its steps.
(O3) The reference theories' subtotals are the sums of their rows, and their total is 269.93.
(O4) The reference takes 23 times as many bits, to the nearest whole number, 23.18 to two decimals; 23.83 for particles
  and gravity, and 20.06 for cosmology.
What it does not check: how many answers a question has (the pricing rules of the Supplement, "Bits in and bits out"),
and that a step with the price zero is proved.
-/

namespace Ledger

/-! ## O1. Prices as logarithms -/

/-- log2 n, printed in hundredths, is k: k - 1/2 <= 100 log2 n < k + 1/2, or 2 k - 1 <= 200 log2 n < 2 k + 1, written
without a logarithm. -/
def Prints (n k : Nat) : Prop := 2 ^ (2 * k) ≤ 2 * n ^ 200 ∧ n ^ 200 < 2 ^ (2 * k + 1)
instance (n k : Nat) : Decidable (Prints n k) := inferInstanceAs (Decidable (_ ∧ _))

/-- A sum of logarithms is the logarithm of the product: if a <= q log2 m and b <= q log2 n, then a + b <= q log2 (m n);
and the same from above. -/
theorem logs_add (m n q a b : Nat) :
    (2 ^ a ≤ m ^ q → 2 ^ b ≤ n ^ q → 2 ^ (a + b) ≤ (m * n) ^ q) ∧
    (m ^ q ≤ 2 ^ a → n ^ q ≤ 2 ^ b → (m * n) ^ q ≤ 2 ^ (a + b)) := by
  rw [Nat.pow_add, Nat.mul_pow]
  exact ⟨fun h k => Nat.mul_le_mul h k, fun h k => Nat.mul_le_mul h k⟩

/-- The number of answers of some steps together. -/
def answersOf (l : List Step) : Nat := l.foldr (fun s n => s.answers * n) 1
def sum (l : List Nat) : Nat := l.foldr (· + ·) 0

/-- Every printed price is log2 of its number of answers, to two decimals. -/
theorem prices_are_logarithms : ∀ s ∈ steps, Prints s.answers s.price := by decide +kernel

/-- So is what the step would cost as an assumption, for some whole number of answers. -/
theorem refused_are_logarithms : ∀ s ∈ steps, Prints s.rivals s.refused := by decide +kernel

/-- As an assumption, a step never costs less than its price. -/
theorem refused_no_less : ∀ s ∈ steps, s.price ≤ s.refused := by decide +kernel

/-! ## O2. The theory's total -/

/-- The table has 123 priced rows, and nine choices are paid for in eight of them; the others cost nothing. -/
theorem rows : steps.length = 123 ∧ (steps.filter fun s => s.price != 0).length = 8 ∧
    ∀ s ∈ steps, s.price = 0 ↔ s.answers = 1 := by decide +kernel

/-- THE TOTAL: the answers of all steps together are 3200 = 2^7 5^2, so the theory takes log2 3200 bits, printed 11.64. -/
theorem total : answersOf steps = 3200 ∧ 3200 = 2 ^ 7 * 5 ^ 2 ∧ Prints (answersOf steps) 1164 := by decide +kernel

/-- The same with four decimals more than are printed: 11.6438 < log2 3200 < 11.6439. -/
theorem total_closer : 2 ^ 116438 < answersOf steps ^ 10000 ∧ answersOf steps ^ 10000 < 2 ^ 116439 := by decide +kernel

/-- The steps that input i of the paper's table pays for. -/
def paidBy (i : Nat) : List Step := steps.filter fun s => s.input == i

/-- Each row of the paper's table of inputs is the sum of its steps, 2, 4, 5, 2, 2, 10, and 2 answers, so the prices are
1, 2, 2.32, 1, 1, 3.32, and 1; the steps that no input pays for cost nothing; and the printed prices add up to 11.64. -/
theorem table_of_inputs :
    ((List.range 7).map fun i => answersOf (paidBy i)) = [2, 4, 5, 2, 2, 10, 2] ∧
    answersOf (paidBy 7) = 1 ∧
    (∀ i, i < 7 → Prints (answersOf (paidBy i)) (printedInputs.getD i 0)) ∧
    printedInputs = [100, 200, 232, 100, 100, 332, 100] ∧ sum printedInputs = 1164 := by decide +kernel

/-- The steps that belong to cosmology: how much an uninterrupted measurement counts beside a pair outside, one of the two questions that
the sixth row answers, and that the ticks condense once, the seventh row. -/
def cosmology : List Step := (paidBy 5).filter (fun s => s.answers == 2) ++ paidBy 6
/-- All others that have a price. -/
def particles : List Step := (List.range 5).flatMap paidBy ++ (paidBy 5).filter (fun s => s.answers != 2)

/-- Particles and gravity take log2 800 bits, printed 9.64, and cosmology log2 4, which is 2; together they are the total. -/
theorem split : cosmology.map (·.price) = [100, 100] ∧ particles.map (·.price) = [100, 200, 232, 100, 100, 232] ∧
    Prints (answersOf particles) 964 ∧ answersOf particles = 800 ∧ Prints (answersOf cosmology) 200 ∧
    answersOf particles * answersOf cosmology = answersOf steps := by decide +kernel

/-! ## O3. The reference theories -/

/-- The printed subtotals are the sums of their rows, 46 in all, and the total is 269.93: 229.81 for particles and gravity,
40.12 for cosmology. -/
theorem reference_totals :
    referenceBlocks.map sum = referenceSubtotals ∧ (referenceBlocks.map List.length) = [5, 6, 25, 10] ∧
    referenceSubtotals = [800, 758, 21423, 4012] ∧ sum referenceSubtotals = 26993 ∧
    sum (referenceSubtotals.take 3) = 22981 := by decide +kernel

/-! ## O4. How many times as many -/

/-- t hundredths of a bit are f/100 times log2 n, to two decimals: (f - 1/2) log2 n <= t < (f + 1/2) log2 n. -/
def Times (t n f : Nat) : Prop := n ^ (2 * f - 1) ≤ 2 ^ (2 * t) ∧ 2 ^ (2 * t) < n ^ (2 * f + 1)
instance (t n f : Nat) : Decidable (Times t n f) := inferInstanceAs (Decidable (_ ∧ _))

/-- About 23 times as many bits: 23 is the nearest whole number to 269.93/log2 3200, so to (100 * 269.93)/(100 log2 3200). -/
theorem about_23 : answersOf steps ^ (100 * (2 * 23 - 1)) ≤ 2 ^ (2 * sum referenceSubtotals) ∧
    2 ^ (2 * sum referenceSubtotals) < answersOf steps ^ (100 * (2 * 23 + 1)) := by decide +kernel

/-- To two decimals the factor is 23.18, for particles and gravity 23.83, and for cosmology 20.06. -/
theorem factors : Times (sum referenceSubtotals) (answersOf steps) 2318 ∧
    Times (sum (referenceSubtotals.take 3)) (answersOf particles) 2383 ∧
    Times (referenceSubtotals.getD 3 0) (answersOf cosmology) 2006 := by decide +kernel

/-! ## O5. The main theorem -/

theorem main :
    (∀ s ∈ steps, Prints s.answers s.price ∧ Prints s.rivals s.refused ∧ s.price ≤ s.refused) ∧
    (steps.length = 123 ∧ answersOf steps = 3200 ∧ Prints (answersOf steps) 1164) ∧
    (∀ i, i < 7 → Prints (answersOf (paidBy i)) (printedInputs.getD i 0)) ∧ sum printedInputs = 1164 ∧
    (referenceBlocks.map sum = referenceSubtotals ∧ sum referenceSubtotals = 26993) ∧
    Times (sum referenceSubtotals) (answersOf steps) 2318 :=
  ⟨fun s h => ⟨prices_are_logarithms s h, refused_are_logarithms s h, refused_no_less s h⟩, ⟨rows.1, total.1, total.2.2⟩,
    table_of_inputs.2.2.1, table_of_inputs.2.2.2.2, ⟨reference_totals.1, reference_totals.2.2.2.1⟩, factors.1⟩

end Ledger

end ChainTheory
