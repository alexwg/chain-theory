import ChainTheory.Leptons

/- ChainTheory.Census: Part S, the enumeration of the bodies: how a count splits over its sites, at every size.
   Checks the arithmetic of "The enumeration at every size" in Sec. S11 (Particles). -/

set_option autoImplicit false

namespace ChainTheory
namespace Census

/-!
The measure of a network is the sum of d d' over its links. Each link splits into a share for each of its ends, 2, 4, and 6 at a
qubit, a qutrit, and a ququart, and a rest that is never below zero. So a full site adds 4, 12, or 24, and an added site or link
only raises a count. That a body's loops are its core's and one through each hub, and which measurements reach which hubs, are the
paper's.
-/

/-- The share of an end at a site of dimension d. -/
def share (d : Nat) : Nat := 2 * (d - 1)
/-- What is left of a link of dimensions a and b. -/
def rest (a b : Nat) : Nat := (a - 2) * (b - 2)

/-- One link, for all dimensions from two on: a b is the two shares and the rest, which is 0, 0, 0, 1, 2, 4 on the six types. -/
theorem link_splits (a b : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) : a * b = share a + share b + rest a b := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
  simp only [share, rest, Nat.add_sub_cancel_left, show 2 + x - 1 = 1 + x by omega, show 2 + y - 1 = 1 + y by omega]
  grind
theorem rests : [(2, 2), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4)].map (fun t : Nat × Nat => rest t.1 t.2) = [0, 0, 0, 1, 2, 4] := by
  decide

def sum (l : List Nat) : Nat := l.foldr (· + ·) 0

/-- Any network, given by its links and its sites' dimensions, from two on: the measure is the sum of the ends' shares and of the
rests. -/
theorem measure_splits (dim : Nat → Nat) (h : ∀ v, 2 ≤ dim v) (links : List (Nat × Nat)) :
    sum (links.map fun l => dim l.1 * dim l.2) =
      sum (links.map fun l => share (dim l.1) + share (dim l.2)) + sum (links.map fun l => rest (dim l.1) (dim l.2)) := by
  induction links with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons, sum, List.foldr_cons] at ih ⊢
    have := link_splits (dim l.1) (dim l.2) (h _) (h _)
    omega

/-- A full site has as many ends as it has dimensions, so it adds 4, 12, or 24. -/
theorem full_sites : [2, 3, 4].map (fun d => d * share d) = [4, 12, 24] := by decide

/-- A body whose hubs open u labels, with n2, n3, n4 more full sites and the rest X more than another with the same u and the same
strike, counts 3^u (4 n2 + 12 n3 + 24 n4 + X) more: never less. -/
theorem no_less (u base n2 n3 n4 X : Nat) :
    3 ^ u * (base + (4 * n2 + 12 * n3 + 24 * n4 + X)) = 3 ^ u * base + 3 ^ u * (4 * n2 + 12 * n3 + 24 * n4 + X) ∧
    3 ^ u * base ≤ 3 ^ u * (base + (4 * n2 + 12 * n3 + 24 * n4 + X)) :=
  ⟨Nat.mul_add _ _ _, Nat.mul_le_mul_left _ (Nat.le_add_right _ _)⟩

/-- On the electron, the muon, and the tau the links that no measurement fixes count 27 and 40 for each hub: 67, 107, and 147. -/
theorem hubs_count_forty :
    [Leptons.networkE, Leptons.networkM, Leptons.networkT].map (fun w => (w.measure - w.strike, 27 + 40 * w.hubs.length)) =
      [(67, 67), (107, 107), (147, 147)] := by decide +kernel

end Census
end ChainTheory
