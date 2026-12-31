import ChainTheory.Lines

/- ChainTheory.Rings: Part S, an octet ring of three full qutrits whose turn goes one way is one full site whose operator goes that way.
   Checks no statement of the paper but an identity beside two of Sec. S4 (Measurement), "A ring is one site" and "A turn at a full qutrit". -/

set_option autoImplicit false

namespace ChainTheory
namespace Lines

open Lean.Grind

variable {R : Type} [CommRing R]

/-- Three full qutrits in a ring, seen from their three legs, with the operator T on the link from the first to the second. -/
def ring1 (T : M3 R) : T3 R := fun a b c => s3 fun r => s3 fun p => s3 fun q => s3 fun p' =>
  eps a r p * (T p p' * (eps b p' q * eps c q r))
/-- An octet ring that goes one way: the operator T on its three links in turn, with the factors 1, w*, and w. -/
def openRing (w : R) (T : M3 R) : T3 R := fun a b c => ring1 T a b c + w * w * ring1 T b c a + w * ring1 T c a b
/-- The state g goes one way: a step from each of its three ends to the next gives it back with the value w. -/
def GoesOneWay (w : R) (g : T3 R) : Prop := ∀ i j k, g j k i = w * g i j k

/-- The octet ring's operator as one operator at the legs. -/
def atLegs (w : R) (T : M3 R) : M3 R := fun a b => (w * w - w) * T a b + (w * w - 1) * T b a
/-- The operator that a state of three qutrits has at its first end. -/
def held (g : T3 R) : M3 R := fun i p => s3 fun j => s3 fun k => eps p j k * g i j k

theorem open_ring_goes (w : R) (hw : 1 + w + w * w = 0) (T : M3 R) : GoesOneWay w (openRing w T) := by
  intro i j k; unfold openRing
  generalize ring1 T i j k = x; generalize ring1 T j k i = y; generalize ring1 T k i j = z
  grind

/-- An octet ring whose links' turn T goes one way is, seen from its legs, one full site with an operator that goes the same way. -/
theorem open_ring_is_a_letter (w : R) (hw : 1 + w + w * w = 0) (T : M3 R) (i j k : Fin 3) :
    3 * openRing w T i j k = oneWay w (atLegs w T) i j k := by
  revert i j k
  refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;>
    simp [openRing, ring1, oneWay, atLegs, at1, at2, at3, s3, eps] <;> grind

/-- Every operator that goes one way round a full site is the turn of an octet ring that goes the same way. -/
theorem letter_is_an_open_ring (w : R) (hw : 1 + w + w * w = 0) (W : M3 R) (i j k : Fin 3) :
    oneWay w W i j k = openRing w (fun a b => - (w * w) * W a b - W b a) i j k := by
  revert i j k
  refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;>
    simp [openRing, ring1, oneWay, at1, at2, at3, s3, eps] <;> grind

theorem held_eps (g : T3 R) (i j k : Fin 3) : (s3 fun p => held g i p * eps p j k) = g i j k - g i k j := by
  revert j k
  refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> simp [held, s3, eps] <;> grind
theorem eps_turn : ∀ i j k, (eps i j k : R) = eps j k i := fun i j k => (eps_step i j k).symm

/-- Of the 27 states of three qutrits, those that go one way have an operator without a trace and are three times over that operator going
round one full site. -/
theorem state_is_a_letter (w : R) (hw : 1 + w + w * w = 0) (g : T3 R) (hg : GoesOneWay w g) :
    tr (held g) = 0 ∧ ∀ i j k, 3 * g i j k = oneWay w (held g) i j k := by
  constructor
  · have a := hg 0 1 2; have b := hg 1 2 0; have c := hg 0 2 1; have d := hg 2 1 0
    simp [tr, held, s3, eps]; grind
  · intro i j k
    have e1 : at1 (held g) eps i j k = g i j k - g i k j := held_eps g i j k
    have e2 : at2 (held g) eps i j k = g j k i - g j i k := by
      rw [← held_eps g j k i]; exact s3_congr fun p => by rw [eps_turn i p k]
    have e3 : at3 (held g) eps i j k = g k i j - g k j i := by
      rw [← held_eps g k i j]; exact s3_congr fun p => by rw [eps_turn p i j]
    have a := hg i j k; have b := hg j k i; have c := hg i k j; have d := hg k j i
    unfold oneWay; rw [e1, e2, e3, a, b, a, c, d, c]
    generalize g i j k = x; generalize g i k j = y
    grind
theorem letter_held (w : R) (hw : 1 + w + w * w = 0) (W : M3 R) (tw : tr W = 0) : held (oneWay w W) = sc 3 W := by
  simp only [tr, s3] at tw
  apply ext3
  refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> simp [held, oneWay, at1, at2, at3, s3, eps, sc] <;> grind

/-- THE IDENTITY. For either way, w or its inverse, the following are one and the same for a state of three qutrits: that a step from
each end to the next gives it back with the value w; that it is an operator without a trace which goes this way round one full site; and
that it is an octet ring, whose three links' turn, without a trace, goes this way. The operator belongs to the state, so there are eight
such states, as many as operators. -/
theorem one_way_ring (third : R) (ht : 3 * third = 1) (w : R) (hw : 1 + w + w * w = 0) (g : T3 R) :
    (GoesOneWay w g ↔ ∃ W, tr W = 0 ∧ g = oneWay w W) ∧ (GoesOneWay w g ↔ ∃ T, tr T = 0 ∧ g = openRing w T) ∧
      ∀ W W' : M3 R, tr W = 0 → tr W' = 0 → oneWay w W = oneWay w W' → W = W' := by
  have h3 : ∀ x y : R, 3 * x = 3 * y → x = y := fun x y e => by
    have := congrArg (third * ·) e
    simp only [← Semiring.mul_assoc] at this
    rwa [show third * 3 = 1 by grind, Semiring.one_mul, Semiring.one_mul] at this
  have goes : ∀ W : M3 R, GoesOneWay w (oneWay w W) := fun W i j k => one_way_step w hw W i j k
  have linear : ∀ (c : R) (W : M3 R) (i j k : Fin 3), oneWay w (sc c W) i j k = c * oneWay w W i j k := fun c W i j k => by
    simp only [oneWay, at1, at2, at3, s3, sc]; grind
  have fwd : GoesOneWay w g → ∃ W, tr W = 0 ∧ g = oneWay w W := fun hg => by
    have s := state_is_a_letter w hw g hg
    refine ⟨sc third (held g), by rw [tr_sc, s.1]; grind, ?_⟩
    funext i j k; rw [linear, ← s.2 i j k]; grind
  refine ⟨⟨fwd, ?_⟩, ⟨fun hg => ?_, ?_⟩, fun W W' tW tW' e => ?_⟩
  · rintro ⟨W, -, rfl⟩; exact goes W
  · obtain ⟨W, tW, e⟩ := fwd hg
    refine ⟨fun a b => - (w * w) * W a b - W b a, ?_, ?_⟩
    · simp only [tr, s3] at *; grind
    · rw [e]; funext i j k; exact letter_is_an_open_ring w hw W i j k
  · rintro ⟨T, -, rfl⟩; exact open_ring_goes w hw T
  · have a := letter_held w hw W tW
    rw [e, letter_held w hw W' tW'] at a
    apply ext3; intro i j
    exact (h3 _ _ (congrFun (congrFun a i) j)).symm

end Lines
end ChainTheory
