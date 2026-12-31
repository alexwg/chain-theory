import ChainTheory.Rules

/- ChainTheory.Mirrors: Part S, a body that walks alone reaches past every number of links, and with its conjugate (`mirror` in the names here) it does not.
   Checks a step behind the paper's Proposition "Conjugates", on the walk of Sec. S9 (Fields, What the continuum description assumes). -/

set_option autoImplicit false

namespace ChainTheory
namespace Mirrors

open Lean.Grind
open Rules (sum sum_zero sum_congr sum_one)

section
variable {K : Type} [CommRing K]

/-! ## The whole walk keeps to its cone -/

/-- One hop of the walk on a line, on the amplitudes of the two docks at each point: a coin c, s, with one dock moved on by one link and the
other back by one. -/
def step (c s : K) (f : (Int → K) × (Int → K)) : (Int → K) × (Int → K) :=
  (fun x => c * f.1 (x - 1) - s * f.2 x, fun x => s * f.1 x + c * f.2 (x + 1))
def steps (c s : K) : Nat → (Int → K) × (Int → K) → (Int → K) × (Int → K)
  | 0, f => f
  | t + 1, f => step c s (steps c s t f)
/-- After t hops, what began at the point 0 lies within t links of it. -/
theorem cone (c s : K) (f : (Int → K) × (Int → K)) (start : ∀ x, x ≠ 0 → f.1 x = 0 ∧ f.2 x = 0) :
    ∀ (t : Nat) (x : Int), t < x.natAbs → (steps c s t f).1 x = 0 ∧ (steps c s t f).2 x = 0
  | 0, x, h => start x (by omega)
  | t + 1, x, h => by
    have a := cone c s f start t (x - 1) (by omega)
    have b := cone c s f start t x (by omega)
    have d := cone c s f start t (x + 1) (by omega)
    simp only [steps, step, a.1, b.1, b.2, d.2]; constructor <;> grind

/-- The walk turns each wave by two opposite phases. Two hops are c times the hop's moves by one link either way, less no hop at all, so the
two phases undo each other, and together they are c times the two moves. -/
theorem two_energies (c s : K) (one : c * c + s * s = 1) (f : (Int → K) × (Int → K)) (x : Int) :
    (steps c s 2 f).1 x = c * ((step c s f).1 (x - 1) + (step c s f).1 (x + 1)) - f.1 x ∧
      (steps c s 2 f).2 x = c * ((step c s f).2 (x - 1) + (step c s f).2 (x + 1)) - f.2 x := by
  simp only [steps, step, show x - 1 + 1 = x by omega, show x + 1 - 1 = x by omega]
  constructor <;> grind

/-! ## Kept to bodies alone, no hop has a cone -/

/-- A change that moves by j links with the amplitude f j reaches R links at most. -/
def Within (R : Nat) (f : Int → K) : Prop := ∀ j : Int, R < j.natAbs → f j = 0
/-- One such change after another. -/
def after (R : Nat) (f g : Int → K) (x : Int) : K := sum (2 * R + 1) fun i => f ((i : Nat) - R) * g (x - ((i : Nat) - R))

theorem after_one (R : Nat) (f g : Int → K) (hf : Within R f) (x p : Int) (h : ∀ j, j ≠ p → f j * g (x - j) = 0) :
    after R f g x = f p * g (x - p) := by
  unfold after
  by_cases hp : p.natAbs ≤ R
  · have e : (((p + R).toNat : Nat) : Int) - R = p := by omega
    rw [sum_one _ ⟨(p + R).toNat, by omega⟩]
    · simp only [e]
    · intro i hi; refine h _ fun e' => hi ?_
      apply Fin.ext; simp only; omega
  · rw [hf p (by omega), sum_congr (g := fun _ => 0), sum_zero]
    · grind
    · intro i; refine h _ fun e' => ?_
      have := i.isLt; omega

/-- The farthest point that a change reaches on one side. -/
theorem farthest (R : Nat) (f : Int → K) (hf : Within R f) (j : Int) (hj : f j ≠ 0) : ∃ p, f p ≠ 0 ∧ ∀ i, p < i → f i = 0 := by
  have go : ∀ (n : Nat) (j : Int), f j ≠ 0 → (R : Int) - j ≤ n → ∃ p, f p ≠ 0 ∧ ∀ i, p < i → f i = 0 := fun n => by
    induction n with
    | zero => exact fun j hj hn => ⟨j, hj, fun i hi => hf i (by omega)⟩
    | succ n ih =>
      intro j hj hn
      by_cases h : ∃ i, j < i ∧ f i ≠ 0
      · obtain ⟨i, hi, hi'⟩ := h; exact ih i hi' (by omega)
      · exact ⟨j, hj, fun i hi => Classical.byContradiction fun e => h ⟨i, hi, e⟩⟩
  exact go ((R : Int) - j).toNat j hj (by omega)

theorem nearest (R : Nat) (f : Int → K) (hf : Within R f) (j : Int) (hj : f j ≠ 0) : ∃ p, f p ≠ 0 ∧ ∀ i, i < p → f i = 0 := by
  obtain ⟨p, h, h'⟩ := farthest R (fun j => f (-j)) (fun j hj => hf _ (by omega)) (-j) (by simpa using hj)
  exact ⟨-p, h, fun i hi => by have := h' (-i) (by omega); simpa using this⟩

/-- A STEP BEHIND PROPOSITION "Conjugates". On the walk, a hop of a body alone, `body`, and a hop of its conjugate alone, `mirror`, undo
each other, and together they move by one link either way with the amplitude c, the coin's (`two_energies`). If the body has a mass (c is
neither 0 nor plus or minus 1), no such hops reach a bounded number of links, however large. So a hop of bodies alone reaches outside the
light cone, and the whole walk, with the conjugates, does not (`cone`). -/
theorem bodies_alone (dom : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0) (c : K) (h0 : c ≠ 0) (h1 : c * c ≠ 1) (R : Nat) (body mirror : Int → K)
    (hb : Within R body) (hm : Within R mirror) (undo : ∀ x, after R body mirror x = if x = 0 then 1 else 0)
    (both : ∀ x, body x + mirror x = if x = 1 ∨ x = -1 then c else 0) : False := by
  have none : ∀ f g : Int → K, (∀ j, f j * g (0 - j) = 0) → after R f g 0 = 0 := fun f g h => by
    unfold after; exact (sum_congr fun i => h _).trans (sum_zero _)
  have one : (1 : K) ≠ 0 := fun e => h0 (by
    have : c = c * 1 := by grind
    rw [this, e]; grind)
  have some : ∃ j, body j ≠ 0 ∧ mirror (0 - j) ≠ 0 := Classical.byContradiction fun e => one (by
    have u := undo 0
    rw [none body mirror fun j => Classical.byContradiction fun z => e ⟨j, fun h => z (by rw [h]; grind), fun h => z (by rw [h]; grind)⟩] at u
    simpa using u.symm)
  obtain ⟨j, hj, hj'⟩ := some
  obtain ⟨p, pn, pu⟩ := farthest R body hb j hj
  obtain ⟨q, qn, qu⟩ := farthest R mirror hm _ hj'
  obtain ⟨p', pn', pl⟩ := nearest R body hb j hj
  obtain ⟨q', qn', ql⟩ := nearest R mirror hm _ hj'
  have top : p + q = 0 := Classical.byContradiction fun e => by
    have u := undo (p + q)
    rw [after_one R body mirror hb _ p fun j hj => by
      by_cases h : p < j
      · rw [pu j h]; grind
      · rw [qu (p + q - j) (by omega)]; grind, ite_eq_right e, show p + q - p = q by omega] at u
    rcases dom _ _ u with z | z
    · exact pn z
    · exact qn z
  have low : p' + q' = 0 := Classical.byContradiction fun e => by
    have u := undo (p' + q')
    rw [after_one R body mirror hb _ p' fun j hj => by
      by_cases h : j < p'
      · rw [pl j h]; grind
      · rw [ql (p' + q' - j) (by omega)]; grind, ite_eq_right e, show p' + q' - p' = q' by omega] at u
    rcases dom _ _ u with z | z
    · exact pn' z
    · exact qn' z
  have h1' : p' ≤ p := Int.not_lt.mp fun h => pn (pl p h)
  have h2' : q' ≤ q := Int.not_lt.mp fun h => qn (ql q h)
  have b0 : ∀ i, i ≠ p → body i = 0 := fun i hi => by
    by_cases h : p < i
    · exact pu i h
    · exact pl i (by omega)
  have m0 : ∀ i, i ≠ -p → mirror i = 0 := fun i hi => by
    by_cases h : q < i
    · exact qu i h
    · exact ql i (by omega)
  have u := undo 0
  rw [after_one R body mirror hb 0 p fun j hj => by rw [b0 j hj]; grind] at u
  simp only [ite_true] at u
  have right := both 1
  have left := both (-1)
  simp only [true_or, or_true, ite_true] at right left
  by_cases e : p = 1
  · subst e
    rw [m0 1 (by omega)] at right; rw [b0 (-1) (by omega)] at left
    rw [show (0 : Int) - 1 = -1 by omega] at u
    exact h1 (by grind)
  · by_cases e' : p = -1
    · subst e'
      rw [b0 1 (by omega)] at right; rw [m0 (-1) (by omega)] at left
      rw [show (0 : Int) - -1 = 1 by omega] at u
      exact h1 (by grind)
    · rw [b0 1 (fun h => e h.symm), m0 1 (by omega)] at right
      exact h0 (by grind)
end

end Mirrors
end ChainTheory
