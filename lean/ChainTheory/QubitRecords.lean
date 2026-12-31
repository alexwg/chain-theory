import ChainTheory.Records
import ChainTheory.Witness

/- ChainTheory.QubitRecords: Part S, the operators on a qubit meet the hypotheses of `Records`.
   Checks that the statement for the paper's Theorem "Records" is not empty, with the measurement of a qubit as its example. -/

set_option autoImplicit false

namespace ChainTheory
namespace QubitRecords

open Lean.Grind
open Witness (Q2)

/-- Operators on a qubit with entries in Q(i). -/
structure Op2 where
  a : Q2
  b : Q2
  c : Q2
  d : Q2

namespace Op2
theorem ext' {x y : Op2} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c) (h4 : x.d = y.d) : x = y := by cases x; cases y; simp_all
def npow (x : Op2) : Nat → Op2
  | 0 => ⟨1, 0, 0, 1⟩
  | n + 1 => ⟨(npow x n).a * x.a + (npow x n).b * x.c, (npow x n).a * x.b + (npow x n).b * x.d,
      (npow x n).c * x.a + (npow x n).d * x.c, (npow x n).c * x.b + (npow x n).d * x.d⟩
instance : Add Op2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Mul Op2 := ⟨fun x y => ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d, x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩⟩
instance : Neg Op2 := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance : Sub Op2 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩
instance : HPow Op2 Nat Op2 := ⟨npow⟩
instance instNat : NatCast Op2 := ⟨fun n => ⟨n, 0, 0, n⟩⟩
instance instOf (n : Nat) : OfNat Op2 n := ⟨⟨OfNat.ofNat n, 0, 0, OfNat.ofNat n⟩⟩
instance instInt : IntCast Op2 := ⟨fun n => ⟨n, 0, 0, n⟩⟩
instance : SMul Nat Op2 := ⟨fun n x => ⟨n * x.a, n * x.b, n * x.c, n * x.d⟩⟩
instance : SMul Int Op2 := ⟨fun n x => ⟨n * x.a, n * x.b, n * x.c, n * x.d⟩⟩
@[simp] theorem add_a (x y : Op2) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : Op2) : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_c (x y : Op2) : (x + y).c = x.c + y.c := rfl
@[simp] theorem add_d (x y : Op2) : (x + y).d = x.d + y.d := rfl
@[simp] theorem mul_a (x y : Op2) : (x * y).a = x.a * y.a + x.b * y.c := rfl
@[simp] theorem mul_b (x y : Op2) : (x * y).b = x.a * y.b + x.b * y.d := rfl
@[simp] theorem mul_c (x y : Op2) : (x * y).c = x.c * y.a + x.d * y.c := rfl
@[simp] theorem mul_d (x y : Op2) : (x * y).d = x.c * y.b + x.d * y.d := rfl
@[simp] theorem neg_a (x : Op2) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : Op2) : (-x).b = -x.b := rfl
@[simp] theorem neg_c (x : Op2) : (-x).c = -x.c := rfl
@[simp] theorem neg_d (x : Op2) : (-x).d = -x.d := rfl
@[simp] theorem sub_a (x y : Op2) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : Op2) : (x - y).b = x.b - y.b := rfl
@[simp] theorem sub_c (x y : Op2) : (x - y).c = x.c - y.c := rfl
@[simp] theorem sub_d (x y : Op2) : (x - y).d = x.d - y.d := rfl
@[simp] theorem of_a (n : Nat) : (OfNat.ofNat n : Op2).a = OfNat.ofNat n := rfl
@[simp] theorem of_b (n : Nat) : (OfNat.ofNat n : Op2).b = 0 := rfl
@[simp] theorem of_c (n : Nat) : (OfNat.ofNat n : Op2).c = 0 := rfl
@[simp] theorem of_d (n : Nat) : (OfNat.ofNat n : Op2).d = OfNat.ofNat n := rfl
@[simp] theorem zero_a : (0 : Op2).a = 0 := rfl
@[simp] theorem zero_b : (0 : Op2).b = 0 := rfl
@[simp] theorem zero_c : (0 : Op2).c = 0 := rfl
@[simp] theorem zero_d : (0 : Op2).d = 0 := rfl
@[simp] theorem one_a : (1 : Op2).a = 1 := rfl
@[simp] theorem one_b : (1 : Op2).b = 0 := rfl
@[simp] theorem one_c : (1 : Op2).c = 0 := rfl
@[simp] theorem one_d : (1 : Op2).d = 1 := rfl
@[simp] theorem nat_a (n : Nat) : (n : Op2).a = n := rfl
@[simp] theorem nat_b (n : Nat) : (n : Op2).b = 0 := rfl
@[simp] theorem nat_c (n : Nat) : (n : Op2).c = 0 := rfl
@[simp] theorem nat_d (n : Nat) : (n : Op2).d = n := rfl
@[simp] theorem int_a (n : Int) : (n : Op2).a = n := rfl
@[simp] theorem int_b (n : Int) : (n : Op2).b = 0 := rfl
@[simp] theorem int_c (n : Int) : (n : Op2).c = 0 := rfl
@[simp] theorem int_d (n : Int) : (n : Op2).d = n := rfl
@[simp] theorem nsmul_a (n : Nat) (x : Op2) : (n • x).a = n * x.a := rfl
@[simp] theorem nsmul_b (n : Nat) (x : Op2) : (n • x).b = n * x.b := rfl
@[simp] theorem nsmul_c (n : Nat) (x : Op2) : (n • x).c = n * x.c := rfl
@[simp] theorem nsmul_d (n : Nat) (x : Op2) : (n • x).d = n * x.d := rfl
@[simp] theorem zsmul_a (n : Int) (x : Op2) : (n • x).a = n * x.a := rfl
@[simp] theorem zsmul_b (n : Int) (x : Op2) : (n • x).b = n * x.b := rfl
@[simp] theorem zsmul_c (n : Int) (x : Op2) : (n • x).c = n * x.c := rfl
@[simp] theorem zsmul_d (n : Int) (x : Op2) : (n • x).d = n * x.d := rfl

instance : Ring Op2 where
  add_zero x := by apply ext' <;> simp <;> grind
  add_comm x y := by apply ext' <;> simp <;> grind
  add_assoc x y z := by apply ext' <;> simp <;> grind
  mul_assoc x y z := by apply ext' <;> simp <;> grind
  mul_one x := by apply ext' <;> simp <;> grind
  one_mul x := by apply ext' <;> simp <;> grind
  left_distrib x y z := by apply ext' <;> simp <;> grind
  right_distrib x y z := by apply ext' <;> simp <;> grind
  zero_mul x := by apply ext' <;> simp <;> grind
  mul_zero x := by apply ext' <;> simp <;> grind
  neg_add_cancel x := by apply ext' <;> simp <;> grind
  sub_eq_add_neg x y := by apply ext' <;> simp <;> grind
  pow_zero x := rfl
  pow_succ x n := rfl
  ofNat_succ n := ext' (Semiring.ofNat_succ (α := Q2) n) (by simp; grind) (by simp; grind) (Semiring.ofNat_succ (α := Q2) n)
  ofNat_eq_natCast n := rfl
  nsmul_eq_natCast_mul n x := by apply ext' <;> simp <;> grind
  zsmul_natCast_eq_nsmul n x := by
    have e : ((n : Int) : Q2) = (n : Q2) := Ring.intCast_natCast n
    apply ext' <;> simp only [zsmul_a, zsmul_b, zsmul_c, zsmul_d, nsmul_a, nsmul_b, nsmul_c, nsmul_d, e]
  intCast_ofNat n := ext' (Ring.intCast_ofNat (α := Q2) n) rfl rfl (Ring.intCast_ofNat (α := Q2) n)
  intCast_neg n := by apply ext' <;> simp <;> grind
  neg_zsmul n x := by apply ext' <;> simp <;> grind
end Op2

/-- The adjoint, the real numbers, i, and the real part of the trace. -/
def operators : Records.Operators Op2 Rat where
  star x := ⟨Q2.bar x.a, Q2.bar x.c, Q2.bar x.b, Q2.bar x.d⟩
  real t := ⟨⟨t, 0⟩, 0, 0, ⟨t, 0⟩⟩
  i := ⟨⟨0, 1⟩, 0, 0, ⟨0, 1⟩⟩
  tr x := x.a.re + x.d.re
  star_add x y := by apply Op2.ext' <;> apply Q2.ext' <;> simp [Q2.bar] <;> grind
  star_mul x y := by apply Op2.ext' <;> apply Q2.ext' <;> simp [Q2.bar] <;> grind
  star_star x := by apply Op2.ext' <;> apply Q2.ext' <;> simp [Q2.bar]
  star_real t := by apply Op2.ext' <;> apply Q2.ext' <;> simp [Q2.bar] <;> grind
  star_i := by apply Op2.ext' <;> apply Q2.ext' <;> simp [Q2.bar] <;> grind
  real_add s t := by apply Op2.ext' <;> apply Q2.ext' <;> simp <;> grind
  real_mul s t := by apply Op2.ext' <;> apply Q2.ext' <;> simp <;> grind
  real_one := by apply Op2.ext' <;> apply Q2.ext' <;> simp
  real_comm t x := by apply Op2.ext' <;> apply Q2.ext' <;> simp <;> grind
  i_comm x := by apply Op2.ext' <;> apply Q2.ext' <;> simp <;> grind
  i_i := by apply Op2.ext' <;> apply Q2.ext' <;> simp <;> grind
  tr_add x y := by simp; grind
  tr_comm x y := by simp; grind
  tr_real t x := by simp; grind
  tr_star x := by simp [Q2.bar]
  pos x := by
    have sq := fun a : Rat => Means.square_nonneg a
    have h1 := sq x.a.re; have h2 := sq x.a.im; have h3 := sq x.b.re; have h4 := sq x.b.im
    have h5 := sq x.c.re; have h6 := sq x.c.im; have h7 := sq x.d.re; have h8 := sq x.d.im
    simp [Q2.bar]; grind

/-- A measurement of a qubit in one basis: its two outcomes. -/
def outcome : Fin 2 → Op2
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 0, 0, 1⟩
theorem outcomes : Records.Outcomes operators 2 outcome where
  own j := match j with | 0 | 1 => by apply Op2.ext' <;> apply Q2.ext' <;> simp [operators, outcome, Q2.bar]
  sure j := match j with | 0 | 1 => by apply Op2.ext' <;> apply Q2.ext' <;> simp [outcome] <;> grind
  apart j k h := by
    match j, k with
    | 0, 0 | 1, 1 => exact absurd rfl h
    | 0, 1 | 1, 0 => apply Op2.ext' <;> apply Q2.ext' <;> simp [outcome] <;> grind
  all := by apply Op2.ext' <;> apply Q2.ext' <;> simp [Records.total, outcome] <;> grind
  ways j := match j with | 0 | 1 => by simp [operators, outcome]; grind

/-- The one map of the theorem "Records" for this measurement: it keeps the two entries on the diagonal, the chances, and drops the two
off it, which no outcome holds. Every positive linear map onto what the outcomes generate that leaves this unchanged and keeps the trace
does the same. -/
theorem a_qubit_measured (F : Op2 → Op2) (hF : Records.Predicts operators (Records.Generated operators 2 outcome) F) (x : Op2) :
    F x = ⟨x.a, 0, 0, x.d⟩ := by
  rw [Records.only_one (Records.generated outcomes) hF (Records.the_mean outcomes) x]
  apply Op2.ext' <;> apply Q2.ext' <;> simp [Records.mean, Records.total, Records.number, operators, outcome] <;> grind

end QubitRecords
end ChainTheory
