import ChainTheory.Lines

/- ChainTheory.Sites: Part S, planes, labels, colors, and ends at one full site.
   Checks Sec. S20 (Quarks), Sec. S6 (Histories, Lemma "What two swaps share"), and Secs. S15 and S17 (orders and ends). -/

set_option autoImplicit false

namespace ChainTheory
namespace Lines

open Lean.Grind

variable {R : Type} [CommRing R]

/-! ## Planes that nothing records (Lemma "Planes that nothing records") -/

/-- The amplitudes of a pair of the type (2, 3). -/
abbrev K23 (R : Type) := Fin 2 → Fin 3 → R
def s6 (f : Fin 6 → R) : R := f 0 + f 1 + f 2 + f 3 + f 4 + f 5
/-- The projector on the plane of a full pair of norm one: twice the state that it leaves at the qutrit. -/
def plane (f fc : K23 R) : M3 R := fun a b => 2 * (f 0 a * fc 0 b + f 1 a * fc 1 b)

/-- Lemma "Planes that nothing records" (i): for ANY six pairs that one swap distinguishes (they add up to the identity on the two ends),
the six planes add up to four times the identity, so each direction is held with the chance 4/6 = 2/3. -/
theorem planes_add_up (f fc : Fin 6 → K23 R)
    (hc : ∀ i j a b, s6 (fun k => f k i a * fc k j b) = if i = j ∧ a = b then 1 else 0) (a b : Fin 3) :
    s6 (fun k => plane (f k) (fc k) a b) = 4 * (one : M3 R) a b := by
  have h0 := hc 0 0 a b
  have h1 := hc 1 1 a b
  simp only [s6, plane, one, true_and] at *
  split at h0 <;> simp_all <;> grind

/-- Lemma "Planes that nothing records" (i), type (3, 3): the nine turns take an operator that goes over the link into its trace, so its
mean is Tr A / 3. -/
theorem unrecorded_link (w : R) (hw : 1 + w + w * w = 0) (A : M3 R) (i j : Fin 3) :
    (s3 fun a => s3 fun b => mul (mul (disp w a b) A) (dispAdj w a b) i j) = 3 * tr A * (one : M3 R) i j := by
  have h1 : (s3 fun a => s3 fun b => mul (mul (disp w a b) A) (dispAdj w a b) i j)
      = s3 fun p => s3 fun q => (s3 fun a => s3 fun b => dispAdj w a b q j * disp w a b i p) * A p q := by
    simp only [mul, s3]; grind
  rw [h1]; simp only [twirl_exchange w hw]
  revert i j
  refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> simp [s3, tr, one] <;> grind

/-- Lemma "Planes that nothing records" (ii): one plane is unrecorded (any six pairs of its dock link) and goes on over links with the total
turn U; the other is any P' of two directions. The three values alike and the six pairs alike, both hold the label with the chance 8/(3 * 6)
= 4/9, whatever U is, so whatever outcomes the links on the way hold. -/
theorem both_planes (f fc : Fin 6 → K23 R)
    (hc : ∀ i j a b, s6 (fun k => f k i a * fc k j b) = if i = j ∧ a = b then 1 else 0)
    (U Ud P' : M3 R) (hU : mul U Ud = one) (hP : tr P' = 2) :
    s6 (fun k => tr (mul (mul (mul U (plane (f k) (fc k))) Ud) P')) = 8 := by
  have h1 : s6 (fun k => tr (mul (mul (mul U (plane (f k) (fc k))) Ud) P'))
      = tr (mul (mul (mul U (fun a b => s6 (fun k => plane (f k) (fc k) a b))) Ud) P') := by
    generalize hq : (fun k => plane (f k) (fc k)) = q
    have hq' : ∀ k, plane (f k) (fc k) = q k := fun k => by rw [← hq]
    simp only [hq', tr, mul, s3, s6]; grind
  have h2 : (fun a b => s6 (fun k => plane (f k) (fc k) a b)) = sc 4 (one : M3 R) :=
    ext3 fun a b => planes_add_up f fc hc a b
  rw [h1, h2, mul_sc, sc_mul, sc_mul, mul_one3, hU, one_mul3, tr_sc, hP]; grind

/-- Lemma "Planes that nothing records" (ii) on any way at all: let the first plane go on by any change W of operators that is linear and
leaves the identity as it is (links with any labels, full sites, a singlet ring or an octet ring: `out_eq` says so of a site, up to its
factor two). Then both hold the label with the chance 8/(3 * 6) = 4/9. -/
theorem both_planes_any_way (f fc : Fin 6 → K23 R)
    (hc : ∀ i j a b, s6 (fun k => f k i a * fc k j b) = if i = j ∧ a = b then 1 else 0)
    (W : M3 R → M3 R) (hadd : ∀ A B, W (add A B) = add (W A) (W B)) (hsc : ∀ c A, W (sc c A) = sc c (W A))
    (hone : W one = one) (P' : M3 R) (hP : tr P' = 2) :
    s6 (fun k => tr (mul (W (plane (f k) (fc k))) P')) = 8 := by
  have hs : add (add (add (add (add (plane (f 0) (fc 0)) (plane (f 1) (fc 1))) (plane (f 2) (fc 2))) (plane (f 3) (fc 3)))
      (plane (f 4) (fc 4))) (plane (f 5) (fc 5)) = sc 4 one := ext3 fun a b => planes_add_up f fc hc a b
  have h := congrArg (fun X => tr (mul X P')) (congrArg W hs)
  simp only [hadd, hsc, hone] at h
  have ma : ∀ A B : M3 R, tr (mul (add A B) P') = tr (mul A P') + tr (mul B P') := by
    intro A B; simp only [tr, mul, add, s3]; grind
  rw [ma, ma, ma, ma, ma, sc_mul, one_mul3, tr_sc, hP] at h
  simp only [s6]; rw [h]; grind

/-! ## One record, one question (Lemma "One record, one question") -/

/-- The full pair of two qutrits, without its norm, with an operator at either end. -/
def twoLetters (A B : M3 R) : M3 R := fun i j => s3 fun p => s3 fun q => A i p * B j q * (one : M3 R) p q

/-- Lemma "One record, one question" (i): A at the one end and B at the other are the one operator A B^T at the first, or B A^T at the
second. -/
theorem one_letter (A B : M3 R) :
    twoLetters A B = twoLetters (mul A (tp B)) one ∧ twoLetters A B = twoLetters one (mul B (tp A)) := by
  constructor <;>
  · apply ext3; intro i j; revert i j
    refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> simp [twoLetters, mul, tp, one, s3] <;> grind

/-- Lemma "One record, one question" (ii), the mean: at two ends of a full qutrit whose third is not measured, (Tr A Tr B - Tr
AB)/6. -/
theorem two_ends_mean (A B : M3 R) : on3 A B one = tr A * tr B - tr (mul A B) := by
  rw [closed_lines, tr_one, mul_one3, mul_one3, one_mul3]; grind

/-- With whole operators W and its undoing at two ends: the overlap of W at one end with W at another is -3 of 6, so -1/2 (Lemma "The ends
of a full site" (i) at d = 3, Lemma "A turn at a full qutrit" (i)). -/
theorem ends_overlap (W Wd : M3 R) (h : mul Wd W = one) (ht : tr W = 0) (_htd : tr Wd = 0) :
    on3 Wd W one = -3 ∧ on3 (mul Wd W) one one = 6 := by
  constructor
  · rw [two_ends_mean, ht, h, tr_one]; grind
  · rw [h, eps_norm]

/-! ## A label or a color (Lemma "A label or a color") -/

/-- Lemma "A label or a color" (i): a pair whose label W is recorded shows every color Pi (any projector of trace one) with the
chance Tr(Pi W W*)/3 = 1/3, so no color is sure. -/
theorem label_or_color (P W Wd : M3 R) (hW : mul W Wd = one) (hP : tr P = 1) : tr (mul (mul P W) Wd) = 1 := by
  rw [mul_assoc3, hW, mul_one3, hP]

/-- Lemma "A label or a color" (ii): a color or a plane P measured after the operator D is P' = D* P D measured before it, with no phase,
and P' is again a projector with the trace of P. -/
theorem color_passes (P D Dd : M3 R) (h : mul D Dd = one) (hP : mul P P = P) :
    mul P D = mul D (mul (mul Dd P) D) ∧ mul (mul (mul Dd P) D) (mul (mul Dd P) D) = mul (mul Dd P) D
      ∧ tr (mul (mul Dd P) D) = tr P := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_assoc3, ← mul_assoc3, h, one_mul3]
  · rw [mul_assoc3 (mul Dd P) D, ← mul_assoc3 D (mul Dd P) D, ← mul_assoc3 D Dd P, h, one_mul3,
      ← mul_assoc3 (mul Dd P) P D, mul_assoc3 Dd P P, hP]
  · rw [tr_mul_comm, ← mul_assoc3, h, one_mul3]

/-! ## A line of full qutrits (Lemma "What two swaps share" (iv)) -/

/-- What a full qutrit whose third end is not measured makes at its second end of a state X at its first, times two. -/
def out (X : M3 R) : M3 R := fun j j' =>
  s3 fun i => s3 fun i' => s3 fun k => eps i j k * X i i' * eps i' j' k

/-- Lemma "What two swaps share" (iv), first step: (Tr X - X^T)/2. -/
theorem out_eq (X : M3 R) (j j' : Fin 3) : out X j j' = tr X * (one : M3 R) j j' - tp X j j' := by
  revert j j'
  refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> simp [out, eps, tp, tr, one, s3] <;> grind

/-- What a find adds to a uniform state, 3 X - Tr X, comes out turned in sign and halved (`out` holds the factor two). -/
theorem out_halves (X : M3 R) (j j' : Fin 3) :
    3 * out X j j' - tr (out X) * (one : M3 R) j j' = - (3 * tp X j j' - tr X * (one : M3 R) j j') := by
  have ht : tr (out X) = 2 * tr X := by
    simp only [tr, s3, out_eq, one, tp]; simp; grind
  rw [ht, out_eq]; grind

/-- With a label L on the link between two qutrits, recorded, the find is only carried to other colors. -/
theorem out_label (X L Ld : M3 R) (h : mul Ld L = one) (j j' : Fin 3) :
    out (mul (mul L X) Ld) j j' = mul (mul (tp Ld) (out X)) (tp L) j j' + (tr X * (one : M3 R) j j'
      - tr X * mul (tp Ld) (tp L) j j') := by
  have ht : tr (mul (mul L X) Ld) = tr X := by rw [tr_mul_comm, ← mul_assoc3, h, one_mul3]
  rw [out_eq, ht]
  have : mul (mul (tp Ld) (out X)) (tp L) j j'
      = tr X * mul (tp Ld) (tp L) j j' - tp (mul (mul L X) Ld) j j' := by
    rw [show out X = (fun j j' => tr X * (one : M3 R) j j' - tp X j j') from ext3 (out_eq X)]
    have hone : ∀ a b, (one : M3 R) a b = if a = b then 1 else 0 := fun _ _ => rfl
    simp only [mul, tp, s3, hone]; simp; grind
  rw [this]; grind

/-- The chance of one color after n qutrits, times 2^n, from a find at the first: u_0 = 1 for the color found and 0
for the others, and each qutrit takes a chance x into (1 - x)/2 (`out_eq` on the diagonal). -/
def along (u0 : Int) : Nat → Int
  | 0 => u0
  | n + 1 => 2 ^ n - along u0 n

/-- Lemma "What two swaps share" (iv), the end: from two qutrits on, every chance lies between 1/4 and 1/2, so none is zero and no swap at
the far end is sure of what was found; and after two they are 1/2, 1/4 and 1/4. -/
theorem along_bounds (u0 : Int) (h : u0 = 0 ∨ u0 = 1) (n : Nat) :
    2 ^ (n + 2) ≤ 4 * along u0 (n + 2) ∧ 4 * along u0 (n + 2) ≤ 2 * 2 ^ (n + 2) := by
  induction n with
  | zero => rcases h with h | h <;> subst h <;> decide
  | succ n ih =>
    have e : along u0 (n + 1 + 2) = 2 ^ (n + 2) - along u0 (n + 2) := rfl
    have p : (2 : Int) ^ (n + 1 + 2) = 2 * 2 ^ (n + 2) := by rw [show n + 1 + 2 = (n + 2) + 1 from rfl, Int.pow_succ]; grind
    rw [e, p]; omega

theorem along_two : along 1 2 = 2 ∧ along 0 2 = 1 := by decide

/-- The deviation from a uniform chance, 3 u_n - 2^n, only changes its sign, while the weight 2^n doubles: it halves with each qutrit, so
the bits shared, which go as its square, fall to a quarter. -/
theorem along_halves (u0 : Int) (n : Nat) :
    3 * along u0 (n + 1) - 2 ^ (n + 1) = - (3 * along u0 n - 2 ^ n) := by
  have p : (2 : Int) ^ (n + 1) = 2 * 2 ^ n := by rw [Int.pow_succ]; grind
  rw [p]; simp only [along]; omega

/-! ## Ends and orders (Lemmas "The ends of a full site", "An order is an end", and "A turn at a full qutrit") -/

/-- Lemma "The ends of a full site" (i) at d = 3: an operator over all three ends of the one state is its trace, so none without a trace. -/
theorem ends_add_up (W : M3 R) : ∀ i j k,
    at1 W eps i j k + at2 W eps i j k + at3 W eps i j k = tr W * (eps i j k : R) := by
  refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;>
    simp [at1, at2, at3, tr, s3, eps] <;> grind

/-- The one-operator part that Lemma "An order is an end" (i) gives at a qutrit, times six: AB at the end of A, BA at the end of B, less AB
+ BA at the third end, at -1/3, and a number, -Tr(AB)/6. -/
def oneLetterPart (A B : M3 R) : T3 R := fun i j k =>
  -2 * (at1 (mul A B) eps i j k + at2 (mul B A) eps i j k - at3 (add (mul A B) (mul B A)) eps i j k)
    - tr (mul A B) * eps i j k

/-- Lemma "An order is an end" (i) at a qutrit: two operators without a trace at two ends overlap with EVERY single operator X, at any end,
as `oneLetterPart` does. This is itself a sum of single operators, so it is the one operator that the two leave. -/
theorem order_end (A B X : M3 R) (ta : tr A = 0) (tb : tr B = 0) :
    6 * pair (at1 X eps) (at12 A B eps) = pair (at1 X eps) (oneLetterPart A B)
    ∧ 6 * pair (at2 X eps) (at12 A B eps) = pair (at2 X eps) (oneLetterPart A B)
    ∧ 6 * pair (at3 X eps) (at12 A B eps) = pair (at3 X eps) (oneLetterPart A B) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [oneLetterPart, pair, at1, at2, at3, at12, tr, s3, eps, mul, add] at * <;> grind

/-- The two operators leave more than one operator: a part that no operator at one end can make (a decuplet's), seen where all three ends
agree. The lemma speaks of `the one operator that they leave`, not of the whole state. -/
theorem order_end_rest (A B : M3 R) :
    at12 A B eps 0 0 0 = A 0 1 * B 0 2 - A 0 2 * B 0 1 ∧ ∀ X : M3 R,
      at1 X eps 0 0 0 = 0 ∧ at2 X eps 0 0 0 = 0 ∧ at3 X eps 0 0 0 = 0 := by
  constructor
  · simp [at12, s3, eps]; grind
  · intro X; refine ⟨?_, ?_, ?_⟩ <;> simp [at1, at2, at3, s3, eps] <;> grind

end Lines
end ChainTheory
