import ChainTheory.Swap
import ChainTheory.Leptons

/- ChainTheory.SwapNetworks: Part C, continued: the swap on Part B's networks.
   Checks Sec. S3 (Events) on the networks of Sec. S11 (Particles). -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part C, C7. The swap on the networks of Part B

What this module checks, with C1's definitions and Part B's networks: a network of Part B, taken by its links, is a network of
Part C (`ofNetwork`), so C's statements hold for it, a qudit's degree and the measurement bound agreeing (C7); on every network of
Part B an admissible swap keeps each qudit's degree and the number of links (T1, T2); and T9 is not vacuous, on network E. They
stand apart from Part C so that Part C depends on Part 0 alone.
-/

namespace Swap

/-- A network of Part B, taken by its links. -/
def ofNetwork (w : Leptons.Network) : Network := w.links
/-- Network E of Part B: the qutrit triangle 0, 1, 2, the hub 3 (a ququart) with its (3,4) link (3, 0), and the qubits 4 to 8; its links and
its dimensions. -/
def networkE : Network := ofNetwork Leptons.networkE
def dimE (v : Nat) : Nat := Leptons.networkE.dim v

/-- T9 is not vacuous. Network E is simple and meets the hypotheses of both forms of T9. Admissible swaps that cut a
triangle link exist: cutting (0, 1) against (3, 4) is rejected by rank C, and cutting (0, 1) against (4, 5)
obeys rank C and is rejected by the reach rule alone. Some admissible swap obeys both rules. -/
theorem t9_not_vacuous :
    Simple networkE ∧
    (dimE 0 = 3 ∧ dimE 1 = 3 ∧ dimE 2 = 3) ∧ (has networkE 0 1 = true ∧ has networkE 1 2 = true ∧ has networkE 2 0 = true) ∧
    (∀ l ∈ networkE, 3 ≤ rk (dimE l.1) (dimE l.2) → Vtx 0 1 2 l.1 ∨ Vtx 0 1 2 l.2) ∧
    (∀ l ∈ networkE, (Vtx 0 1 2 l.1 ∧ Vtx 0 1 2 l.2) ∨ (dimE l.1 = 4 ∧ Vtx 0 1 2 l.2) ∨
      (Vtx 0 1 2 l.1 ∧ dimE l.2 = 4) ∨ rk (dimE l.1) (dimE l.2) = 2) ∧
    (Admissible networkE 0 1 3 4 ∧ ¬ RankC (dimE 0) (dimE 1) (dimE 3) (dimE 4)) ∧
    (Admissible networkE 0 1 4 5 ∧ RankC (dimE 0) (dimE 1) (dimE 4) (dimE 5) ∧
      ¬ Reach (dimE 0) (dimE 1) (dimE 4) (dimE 5)) ∧
    (Admissible networkE 7 1 4 5 ∧ RankC (dimE 7) (dimE 1) (dimE 4) (dimE 5) ∧
      Reach (dimE 7) (dimE 1) (dimE 4) (dimE 5)) := by
  refine ⟨?_, by decide +kernel⟩
  unfold Simple
  decide +kernel

/-! ## C7. The networks of Part B

A network of Part B is its links with its dimensions, so the statements of this part hold for it through `ofNetwork`. -/

/-- A qudit's degree in a network of Part B is its degree in the network's links. -/
theorem degree_ofNetwork (w : Leptons.Network) (v : Nat) : Leptons.Network.degree w v = degree (ofNetwork w) v := rfl

/-- Part B's measurement bound is this part's measurability. -/
theorem measurable_ofNetwork (x y : Nat) : Leptons.Network.measurable (x, y) = true ↔ Measurable x y := by
  unfold Leptons.Network.measurable Measurable
  exact decide_eq_true_iff

/-- On every network of Part B an admissible swap keeps each qudit's degree and the number of links (T1, T2). -/
theorem networks_kept (w : Leptons.Network) (a b c d : Nat) (h : Admissible (ofNetwork w) a b c d) :
    (∀ v, Leptons.Network.degree ⟨w.dims, swap (ofNetwork w) a b c d⟩ v = Leptons.Network.degree w v) ∧
    (swap (ofNetwork w) a b c d).length = w.links.length :=
  ⟨fun v => degree_swap (ofNetwork w) a b c d h v, length_swap (ofNetwork w) a b c d h⟩

end Swap

end ChainTheory
