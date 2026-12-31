import ChainTheory.Algebra

/- ChainTheory.Lines: Part S, operators (`letter` in the names here) on the closed lines of a full qutrit.
   Checks Sec. S1 (Postulate, Lemma "Closed lines") and Sec. S15 (Couplings, Lemma "Three operators at one site"). -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part S. Operators on closed lines -/

/-!
What this part checks: what operators at the ends of a full site are worth on its one state epsilon, for ANY matrices over
any commutative ring (the complex numbers among them), as polynomial identities: the two orders of three operators (Lemma "Three operators
at one site"), the two orders as two ends (Lemma "An order is an end"), the ends of a full site (Lemmas "The ends of a full site" and "A
turn at a full qutrit"), one operator for two (Lemma "One record, one question"), planes that nothing records (Lemma "Planes that nothing
records"), a label or a color (Lemma "A label or a color"), and what one qutrit after another leaves of a find (Lemma "What two swaps
share"). An operator's adjoint enters as a second matrix with the relations that it needs (`A Ad = 1` and so on), so no complex conjugation
is assumed of the ring; `w` is a number with 1 + w + w^2 = 0, a third of a turn.
What rests on the paper: that the site is in its one state, and which operators stand where. Values are written without
their denominators: the value on epsilon is `on3 / 6`, since `on3 1 1 1 = 6` (`eps_norm`).
This part's theorems depend on Part 0 and on Lean's core alone.
-/

namespace Lines

open Lean.Grind

variable {R : Type} [CommRing R]

/-! ## Three by three matrices over a commutative ring -/

abbrev M3 (R : Type) := Fin 3 → Fin 3 → R
def s3 (f : Fin 3 → R) : R := f 0 + f 1 + f 2
def tr (A : M3 R) : R := s3 fun i => A i i
def mul (A B : M3 R) : M3 R := fun i j => s3 fun k => A i k * B k j
def add (A B : M3 R) : M3 R := fun i j => A i j + B i j
def sc (c : R) (A : M3 R) : M3 R := fun i j => c * A i j
def one : M3 R := fun i j => if i = j then 1 else 0
def tp (A : M3 R) : M3 R := fun i j => A j i

theorem fin3 {p : Fin 3 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) : ∀ i, p i
  | 0 => h0 | 1 => h1 | 2 => h2

omit [CommRing R] in
theorem ext3 {A B : M3 R} (h : ∀ i j, A i j = B i j) : A = B := funext fun i => funext fun j => h i j

theorem mul_assoc3 (A B C : M3 R) : mul (mul A B) C = mul A (mul B C) := by
  apply ext3; intro i j; simp only [mul, s3]; grind
theorem one_mul3 (A : M3 R) : mul one A = A := by
  apply ext3; intro i j; revert i
  apply fin3 <;> simp [mul, s3, one] <;> grind
theorem mul_one3 (A : M3 R) : mul A one = A := by
  apply ext3; intro i j; revert j
  apply fin3 <;> simp [mul, s3, one] <;> grind
theorem sc_mul (c : R) (A B : M3 R) : mul (sc c A) B = sc c (mul A B) := by
  apply ext3; intro i j; simp only [mul, s3, sc]; grind
theorem mul_sc (c : R) (A B : M3 R) : mul A (sc c B) = sc c (mul A B) := by
  apply ext3; intro i j; simp only [mul, s3, sc]; grind
theorem sc_sc (c d : R) (A : M3 R) : sc c (sc d A) = sc (c * d) A := by
  apply ext3; intro i j; simp only [sc]; grind
theorem sc_one (A : M3 R) : sc 1 A = A := by apply ext3; intro i j; simp only [sc]; grind
theorem tr_mul_comm (A B : M3 R) : tr (mul A B) = tr (mul B A) := by simp only [tr, mul, s3]; grind
theorem tr_sc (c : R) (A : M3 R) : tr (sc c A) = c * tr A := by simp only [tr, s3, sc]; grind
theorem tr_add (A B : M3 R) : tr (add A B) = tr A + tr B := by simp only [tr, s3, add]; grind
theorem tr_one : tr (one : M3 R) = 3 := by simp [tr, s3, one]; grind
def det (A : M3 R) : R :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) - A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0)
    + A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)
theorem det_mul (A B : M3 R) : det (mul A B) = det A * det B := by simp only [det, mul, s3]; grind

/-- The one state of a full qutrit, without its norm: epsilon. -/
def eps (i j k : Fin 3) : R :=
  match i, j, k with
  | 0, 1, 2 => 1 | 1, 2, 0 => 1 | 2, 0, 1 => 1
  | 0, 2, 1 => -1 | 2, 1, 0 => -1 | 1, 0, 2 => -1
  | _, _, _ => 0

/-- Six times the value of A, B, C at the three ends of a full qutrit, `<eps| A x B x C |eps>`. -/
def on3 (A B C : M3 R) : R :=
  s3 fun i => s3 fun j => s3 fun k => s3 fun i' => s3 fun j' => s3 fun k' =>
    eps i j k * (A i i' * B j j' * C k k') * eps i' j' k'

theorem eps_norm : on3 (one : M3 R) one one = 6 := by simp [on3, s3, eps, one]; grind

/-! ## Three operators at one site (Lemma "Three operators at one site") -/

/-- The closed lines of three operators at a full qutrit: every order of the ends, with its sign. -/
theorem closed_lines (A B C : M3 R) :
    on3 A B C = tr A * tr B * tr C - tr A * tr (mul B C) - tr B * tr (mul A C) - tr C * tr (mul A B)
      + tr (mul A (mul B C)) + tr (mul A (mul C B)) := by
  simp only [on3, s3, eps, tr, mul]; grind

/-- Lemma "Three operators at one site" (i): three operators without a trace are worth (Tr ABC + Tr ACB)/6, each order once, one sign. -/
theorem three_letters (A B C : M3 R) (ha : tr A = 0) (hb : tr B = 0) (hc : tr C = 0) :
    on3 A B C = tr (mul A (mul B C)) + tr (mul A (mul C B)) := by
  rw [closed_lines, ha, hb, hc]; grind

/-- The undone product in the other order: with A B = l B A, the inverse of A B is l' times that of B A. -/
theorem undo_other_order (A B Ad Bd : M3 R) (l l' : R) (hl : l * l' = 1)
    (hA' : mul Ad A = one) (hB' : mul Bd B = one) (hA : mul A Ad = one) (hB : mul B Bd = one)
    (hAB : mul A B = sc l (mul B A)) : mul Bd Ad = sc l' (mul Ad Bd) := by
  have h1 : mul (mul A B) (mul Bd Ad) = one := by
    rw [mul_assoc3, ← mul_assoc3 B, hB, one_mul3, hA]
  have h2 : mul (mul Ad Bd) (mul (mul A B) (mul Bd Ad)) = sc l (mul Bd Ad) := by
    rw [hAB, sc_mul, mul_sc, mul_assoc3 B, ← mul_assoc3 (mul Ad Bd), mul_assoc3 Ad Bd B, hB', mul_one3,
      ← mul_assoc3 Ad A, hA', one_mul3]
  rw [h1, mul_one3] at h2
  rw [h2, sc_sc, show l' * l = 1 by grind, sc_one]

/-- Lemma "Three operators at one site" (ii), first sentence: if C undoes A B, the value is (1 + l*)/2 (here six times it, 3 + 3 l'). -/
theorem three_letters_order (A B Ad Bd : M3 R) (l l' : R) (hl : l * l' = 1)
    (hA' : mul Ad A = one) (hB' : mul Bd B = one) (hA : mul A Ad = one) (hB : mul B Bd = one)
    (hAB : mul A B = sc l (mul B A)) (ta : tr A = 0) (tb : tr B = 0) (tc : tr (mul Bd Ad) = 0) :
    on3 A B (mul Bd Ad) = 3 + 3 * l' := by
  rw [three_letters A B _ ta tb tc]
  have h1 : mul A (mul B (mul Bd Ad)) = one := by rw [← mul_assoc3 B, hB, one_mul3, hA]
  have h2 : mul A (mul (mul Bd Ad) B) = sc l' one := by
    rw [undo_other_order A B Ad Bd l l' hl hA' hB' hA hB hAB, sc_mul, mul_sc, mul_assoc3 Ad, hB', mul_one3, hA]
  rw [h1, h2, tr_sc, tr_one]; grind

/-- The value is linear in the third operator. -/
theorem on3_add (A B C D : M3 R) : on3 A B (add C D) = on3 A B C + on3 A B D := by
  simp only [on3, s3, eps, add]; grind

/-- Lemma "Three operators at one site" (ii), second sentence: if C undoes A B + B A, the value is 1/2 (six times it is 3), for l a third of
a turn, 1 + l + l' = 0. -/
theorem three_letters_no_order (A B Ad Bd : M3 R) (l l' : R) (hl : l * l' = 1) (h3 : 1 + l + l' = 0)
    (hA' : mul Ad A = one) (hB' : mul Bd B = one) (hA : mul A Ad = one) (hB : mul B Bd = one)
    (hAB : mul A B = sc l (mul B A)) (ta : tr A = 0) (tb : tr B = 0) (tc : tr (mul Bd Ad) = 0) :
    on3 A B (add (mul Bd Ad) (mul Ad Bd)) = 3 := by
  have hu := undo_other_order A B Ad Bd l l' hl hA' hB' hA hB hAB
  have hv : mul Ad Bd = sc l (mul Bd Ad) := by rw [hu, sc_sc, hl, sc_one]
  have hs : ∀ (c : R) (C : M3 R), on3 A B (sc c C) = c * on3 A B C := by
    intro c C; simp only [on3, s3, eps, sc]; grind
  rw [on3_add, hv, hs, three_letters_order A B Ad Bd l l' hl hA' hB' hA hB hAB ta tb tc]; grind

/-- That l is a third of a turn: two whole operators of a qutrit with A B = l B A have l^3 = 1, and the operator that undoes A B has no
trace unless l is one. -/
theorem order_is_a_third (A B Ad Bd : M3 R) (l : R) (hA : mul A Ad = one) (hB : mul B Bd = one)
    (hAB : mul A B = sc l (mul B A)) : l * l * l = 1 := by
  have h1 := congrArg det hAB
  have hs : det (sc l (mul B A)) = l * l * l * det (mul B A) := by simp only [det, sc]; grind
  rw [hs, det_mul, det_mul] at h1
  have hd : ∀ X Y : M3 R, mul X Y = one → det X * det Y = 1 := by
    intro X Y h; rw [← det_mul, h]; simp [det, one]; grind
  have ha := hd A Ad hA
  have hb := hd B Bd hB
  grind

/-! ### (iii) The mean over the eight displacements -/

/-- The clock's powers and the shift: the displacement X^a Z^b, `X |j> = |j+1>`, `Z |j> = w^j |j>`. -/
def pw (w : R) : Fin 3 → R | 0 => 1 | 1 => w | 2 => w * w
def disp (w : R) (a b : Fin 3) : M3 R := fun i j => if i = j + a then pw w (b * j) else 0
/-- Its adjoint (w* = w^2). -/
def dispAdj (w : R) (a b : Fin 3) : M3 R := fun i j => if j = i + a then pw (w * w) (b * i) else 0


theorem disp_unit (w : R) (hw : 1 + w + w * w = 0) :
    ∀ a b i j, mul (disp w a b) (dispAdj w a b) i j = (one : M3 R) i j := by
  refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;>
    simp [mul, s3, disp, dispAdj, one, pw] <;> grind

/-- The nine displacements, one at each of two ends, add up to three times the exchange of the ends. -/
theorem twirl_exchange (w : R) (hw : 1 + w + w * w = 0) :
    ∀ i i' j j', (s3 fun a => s3 fun b => dispAdj w a b i i' * disp w a b j j')
      = if i = j' ∧ j = i' then 3 else 0 := by
  refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;>
    simp [s3, disp, dispAdj, pw] <;> grind

/-- States of the three ends, and the pairing of a bra with a ket. -/
abbrev T3 (R : Type) := Fin 3 → Fin 3 → Fin 3 → R
def pair (f g : T3 R) : R := s3 fun i => s3 fun j => s3 fun k => f i j k * g i j k
/-- The operators A and B at the first two ends. -/
def at12 (A B : M3 R) (g : T3 R) : T3 R := fun i j k => s3 fun i' => s3 fun j' => A i i' * B j j' * g i' j' k
/-- The exchange of the first two ends. -/
def swap12 (g : T3 R) : T3 R := fun i j k => g j i k

/-- What the eight operators without a trace give together: W* at one end and W at the next, on any state. -/
def eight (w : R) (f g : T3 R) : R :=
  (s3 fun a => s3 fun b => pair f (at12 (dispAdj w a b) (disp w a b) g)) - pair f g

theorem s3_congr {f g : Fin 3 → R} (h : ∀ i, f i = g i) : s3 f = s3 g := by rw [funext h]

/-- The eight together are three exchanges less the state itself. -/
theorem eight_sum (w : R) (hw : 1 + w + w * w = 0) (f g : T3 R) :
    eight w f g = 3 * pair f (swap12 g) - pair f g := by
  have hin : ∀ i j k, (s3 fun a => s3 fun b => at12 (dispAdj w a b) (disp w a b) g i j k) = 3 * g j i k := by
    intro i j k
    have h1 : (s3 fun a => s3 fun b => at12 (dispAdj w a b) (disp w a b) g i j k)
        = s3 fun i' => s3 fun j' => (s3 fun a => s3 fun b => dispAdj w a b i i' * disp w a b j j') * g i' j' k := by
      simp only [at12, s3]; grind
    rw [h1]; simp only [twirl_exchange w hw]
    revert i j
    refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> simp [s3] <;> grind
  have hout : (s3 fun a => s3 fun b => pair f (at12 (dispAdj w a b) (disp w a b) g))
      = pair f (fun i j k => s3 fun a => s3 fun b => at12 (dispAdj w a b) (disp w a b) g i j k) := by
    generalize hG : (fun a b => at12 (dispAdj w a b) (disp w a b) g) = G
    have hG' : ∀ a b, at12 (dispAdj w a b) (disp w a b) g = G a b := fun a b => by rw [← hG]
    simp only [hG', pair, s3]; grind
  have hthree : pair f (fun i j k => 3 * g j i k) = 3 * pair f (swap12 g) := by
    simp only [pair, swap12, s3]; grind
  rw [eight, hout, show (fun i j k => s3 fun a => s3 fun b => at12 (dispAdj w a b) (disp w a b) g i j k)
    = (fun i j k => 3 * g j i k) from funext fun i => funext fun j => funext fun k => hin i j k, hthree]

/-- Lemma "Three operators at one site" (iii), no turn recorded: on epsilon the eight add up to -24 where the state itself gives 6, so each
of the eight is found with the mean -24/(8 * 6) = -1/2. -/
theorem mean_no_turn (w : R) (hw : 1 + w + w * w = 0) : eight w eps eps = -24 ∧ pair (eps : T3 R) eps = 6 := by
  rw [eight_sum w hw]; constructor <;> simp [pair, swap12, s3, eps] <;> grind

/-- Lemma "Three operators at one site" (iii), a turn that goes one way: let a step from each end to the next give the state g back with the
value w, and its bra f with w*. Then the eight add up to minus the state's own norm, so the mean is -1/8. -/
theorem mean_one_way (w : R) (hw : 1 + w + w * w = 0) (f g : T3 R) (hg : ∀ i j k, g j k i = w * g i j k)
    (hf : ∀ i j k, f j k i = w * w * f i j k) : eight w f g = - pair f g := by
  have h1 : pair f (swap12 g) = s3 fun i => s3 fun j => s3 fun k => f j k i * g k j i := by
    simp only [pair, swap12, s3]; grind
  have h2 : ∀ i j k, f j k i * g k j i = w * (f i j k * g j i k) := by
    intro i j k; have a := hf i j k; have b := hg k j i; rw [a, b]; grind
  have h3 : pair f (swap12 g) = w * pair f (swap12 g) := by
    calc pair f (swap12 g) = s3 fun i => s3 fun j => s3 fun k => f j k i * g k j i := h1
      _ = s3 fun i => s3 fun j => s3 fun k => w * (f i j k * g j i k) :=
        s3_congr fun i => s3_congr fun j => s3_congr fun k => h2 i j k
      _ = w * pair f (swap12 g) := by simp only [pair, swap12, s3]; grind
  rw [eight_sum w hw]
  have h4 : 3 * pair f (swap12 g) = 0 := by grind
  rw [h4]; grind

/-- One operator at one of the three ends. -/
def at1 (A : M3 R) (g : T3 R) : T3 R := fun i j k => s3 fun p => A i p * g p j k
def at2 (A : M3 R) (g : T3 R) : T3 R := fun i j k => s3 fun p => A j p * g i p k
def at3 (A : M3 R) (g : T3 R) : T3 R := fun i j k => s3 fun p => A k p * g i j p

/-- The operator W going one way round the site: W at the three ends with the factors 1, w*, w. -/
def oneWay (w : R) (W : M3 R) : T3 R := fun i j k => at1 W eps i j k + w * w * at2 W eps i j k + w * at3 W eps i j k

/-- Epsilon does not change when a step carries each end into the next. -/
theorem eps_step : ∀ i j k, (eps j k i : R) = eps i j k := by
  refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> refine fin3 ?_ ?_ ?_ <;> simp [eps]

/-- Such a state has the value w under the step, so `mean_one_way` speaks of the lemma's turn (Lemma "A turn at a full qutrit"
(ii)). -/
theorem one_way_step (w : R) (hw : 1 + w + w * w = 0) (W : M3 R) (i j k : Fin 3) :
    oneWay w W j k i = w * oneWay w W i j k := by
  have h1 : at1 W eps j k i = at2 W (eps : T3 R) i j k := by
    simp only [at1, at2]; exact s3_congr fun p => by rw [eps_step i p k]
  have h2 : at2 W eps j k i = at3 W (eps : T3 R) i j k := by
    simp only [at2, at3]; exact s3_congr fun p => by rw [eps_step i j p]
  have h3 : at3 W eps j k i = at1 W (eps : T3 R) i j k := by
    simp only [at3, at1]; exact s3_congr fun p => by rw [eps_step p j k]
  simp only [oneWay, h1, h2, h3]; grind

end Lines
end ChainTheory
