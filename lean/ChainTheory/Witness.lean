import ChainTheory.Frames

/- ChainTheory.Witness: Part S, the Gaussian rationals meet the hypotheses of `Rules.all_or_none`.
   Checks that the statement for Sec. S41 (Inputs, Lemma "All or none") is not empty. -/

set_option autoImplicit false

namespace ChainTheory
namespace Witness

open Lean.Grind
open Rules

/-! ## The hypotheses of `all_or_none` can be met: the Gaussian rationals -/

/-- a + b i with rational a and b. -/
structure Q2 where
  re : Rat
  im : Rat
deriving DecidableEq

namespace Q2
theorem ext' {x y : Q2} (h : x.re = y.re) (h' : x.im = y.im) : x = y := by cases x; cases y; simp_all
def npow (x : Q2) : Nat → Q2
  | 0 => ⟨1, 0⟩
  | n + 1 => ⟨(npow x n).re * x.re - (npow x n).im * x.im, (npow x n).re * x.im + (npow x n).im * x.re⟩
instance : Add Q2 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Mul Q2 := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : Neg Q2 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub Q2 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : HPow Q2 Nat Q2 := ⟨npow⟩
instance instNat : NatCast Q2 := ⟨fun n => ⟨n, 0⟩⟩
instance instOf (n : Nat) : OfNat Q2 n := ⟨⟨n, 0⟩⟩
instance instInt : IntCast Q2 := ⟨fun n => ⟨n, 0⟩⟩
instance : SMul Nat Q2 := ⟨fun n x => ⟨n * x.re, n * x.im⟩⟩
instance : SMul Int Q2 := ⟨fun n x => ⟨n * x.re, n * x.im⟩⟩
@[simp] theorem add_re (x y : Q2) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_im (x y : Q2) : (x + y).im = x.im + y.im := rfl
@[simp] theorem mul_re (x y : Q2) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] theorem mul_im (x y : Q2) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] theorem neg_re (x : Q2) : (-x).re = -x.re := rfl
@[simp] theorem neg_im (x : Q2) : (-x).im = -x.im := rfl
@[simp] theorem sub_re (x y : Q2) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_im (x y : Q2) : (x - y).im = x.im - y.im := rfl
@[simp] theorem of_re (n : Nat) : (OfNat.ofNat n : Q2).re = n := rfl
@[simp] theorem of_im (n : Nat) : (OfNat.ofNat n : Q2).im = 0 := rfl
@[simp] theorem zero_re : (0 : Q2).re = 0 := rfl
@[simp] theorem zero_im : (0 : Q2).im = 0 := rfl
@[simp] theorem one_re : (1 : Q2).re = 1 := rfl
@[simp] theorem one_im : (1 : Q2).im = 0 := rfl
@[simp] theorem nat_re (n : Nat) : ((n : Q2)).re = n := rfl
@[simp] theorem nat_im (n : Nat) : ((n : Q2)).im = 0 := rfl
@[simp] theorem int_re (n : Int) : ((n : Q2)).re = n := rfl
@[simp] theorem int_im (n : Int) : ((n : Q2)).im = 0 := rfl

instance : CommRing Q2 where
  add_zero x := ext' (by simp <;> grind) (by simp <;> grind)
  add_comm x y := ext' (by simp <;> grind) (by simp <;> grind)
  add_assoc x y z := ext' (by simp <;> grind) (by simp <;> grind)
  mul_assoc x y z := ext' (by simp <;> grind) (by simp <;> grind)
  mul_one x := ext' (by simp <;> grind) (by simp <;> grind)
  one_mul x := ext' (by simp <;> grind) (by simp <;> grind)
  left_distrib x y z := ext' (by simp <;> grind) (by simp <;> grind)
  right_distrib x y z := ext' (by simp <;> grind) (by simp <;> grind)
  zero_mul x := ext' (by simp <;> grind) (by simp <;> grind)
  mul_zero x := ext' (by simp <;> grind) (by simp <;> grind)
  mul_comm x y := ext' (by simp <;> grind) (by simp <;> grind)
  neg_add_cancel x := ext' (by simp <;> grind) (by simp <;> grind)
  sub_eq_add_neg x y := ext' (by simp <;> grind) (by simp <;> grind)
  pow_zero x := rfl
  pow_succ x n := rfl
  ofNat_succ n := ext' (by simp <;> grind) (by simp <;> grind)
  ofNat_eq_natCast n := rfl
  nsmul_eq_natCast_mul n x := ext' (by simp [HSMul.hSMul, SMul.smul] <;> grind) (by simp [HSMul.hSMul, SMul.smul] <;> grind)
  zsmul_natCast_eq_nsmul n x := ext' (congrArg (· * x.re) (Rat.intCast_natCast n)) (congrArg (· * x.im) (Rat.intCast_natCast n))
  intCast_ofNat n := ext' (Rat.intCast_natCast n) rfl
  intCast_neg n := ext' (by simp <;> grind) (by simp <;> grind)
  neg_zsmul n x := ext' (by simp [HSMul.hSMul, SMul.smul] <;> grind) (by simp [HSMul.hSMul, SMul.smul] <;> grind)

def bar (x : Q2) : Q2 := ⟨x.re, -x.im⟩
theorem dom (x y : Q2) (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have h1 := congrArg Q2.re h
  have h2 := congrArg Q2.im h
  simp at h1 h2
  by_cases hx : x.re = 0 ∧ x.im = 0
  · left; exact ext' (by simp [hx.1]) (by simp [hx.2])
  · right
    -- |x|^2 y = x* (x y) = 0
    have e1 : (x.re * x.re + x.im * x.im) * y.re = 0 := by grind
    have e2 : (x.re * x.re + x.im * x.im) * y.im = 0 := by grind
    have sq : ∀ a : Rat, 0 ≤ a * a := by
      intro a; rcases Rat.le_total (a := 0) (b := a) with h | h
      · exact Rat.mul_nonneg h h
      · have := Rat.mul_nonneg (a := -a) (b := -a) (by grind) (by grind); grind
    have pos : x.re * x.re + x.im * x.im ≠ 0 := by
      intro h0
      have a := sq x.re; have b := sq x.im
      have ha : x.re * x.re = 0 := by grind
      have hb : x.im * x.im = 0 := by grind
      exact hx ⟨by grind, by grind⟩
    exact ext' (by simp; grind) (by simp; grind)

/-- The numbers of `Rules.Numbers`: i, one half, and conjugation. -/
def numbers : Numbers Q2 where
  bar := bar
  I := ⟨0, 1⟩
  h := ⟨1/2, 0⟩
  II := by decide +kernel
  hh := by decide +kernel
  bar0 := by decide +kernel
  bar1 := by decide +kernel
  barI := by decide +kernel
  barP := by decide +kernel
  barM := by decide +kernel
end Q2

theorem num_re : ∀ n, (num n : Q2).re = n ∧ (num n : Q2).im = 0
  | 0 => ⟨by simp [num], by simp [num]⟩
  | n + 1 => by have h := num_re n; simp [num, h.1, h.2]; grind

/-- Lemma "All or none" (i) with every hypothesis on the numbers met: at an end of n + 2 states with entries in Q(i), a rule that names no
basis, keeps the numbers, and says the same twice keeps all operators or the numbers alone. -/
theorem all_or_none_here {n : Nat} (r : Rule Q2 (n + 2)) (hr : NamesNoFrame Q2.bar r)
    (one : ∀ k l, r.on (fun i j => if i = j then 1 else 0) k l = if k = l then 1 else 0)
    (twice : ∀ A k l, r.on (r.on A) k l = r.on A k l) :
    (∀ A k l, r.on A k l = A k l)
      ∨ (∀ A k l, num (n + 2) * r.on A k l = if k = l then sum _ (fun i => A i i) else 0) := by
  refine all_or_none Q2.numbers r hr Q2.dom ?_ one twice
  intro b hb
  rcases Q2.dom _ _ hb with h | h
  · exfalso
    have h1 := congrArg Q2.re h
    rw [(num_re (n + 2)).1] at h1
    simp at h1
    have : ((n + 2 : Nat) : Rat) = 0 := by simpa using h1
    have h3 : (n + 2 : Nat) = 0 := by exact_mod_cast this
    omega
  · exact h

end Witness
end ChainTheory
