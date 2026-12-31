/- ChainTheory.Algebra: Part 0, exact arithmetic: integers, matrices, rank, rationals, and the parts' number systems.
   No section of its own: every other module computes in it. -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part 0. Exact arithmetic -/

/-- Integer comparisons as Booleans, through the decidable equality of `Int`. -/
def neZ (x : Int) : Bool := decide (x ≠ 0)
def eqZ (x y : Int) : Bool := decide (x = y)
/-- Rank of a list of integer row vectors (all of one length), by fraction-free Gaussian
elimination. `fuel` bounds the number of pivot steps; fuel at least the number of rows suffices. -/
def rankAux : Nat → List (List Int) → Nat
  | 0, _ => 0
  | fuel + 1, rows =>
    match rows.filter (fun r => r.any neZ) with
    | [] => 0
    | r :: rest =>
      let c := (r.findIdx? neZ).getD 0
      let a := r.getD c 0
      let rest' := rest.map (fun s => List.zipWith (fun x y => a * x - s.getD c 0 * y) s r)
      1 + rankAux fuel rest'
/-- Rank of a list of integer row vectors. -/
def rank (rows : List (List Int)) : Nat := rankAux rows.length rows
/-- Every element satisfies `q`, and every pair of distinct positions satisfies `p`. -/
def allPairs {α : Type} (q : α → Bool) (p : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => q x && xs.all (p x) && allPairs q p xs

/-- Gaussian integers. -/
structure GI where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace GI
def zero : GI := ⟨0, 0⟩
def one : GI := ⟨1, 0⟩
def I : GI := ⟨0, 1⟩
def ofInt (n : Int) : GI := ⟨n, 0⟩
def add (a b : GI) : GI := ⟨a.re + b.re, a.im + b.im⟩
def neg (a : GI) : GI := ⟨-a.re, -a.im⟩
def sub (a b : GI) : GI := add a (neg b)
def mul (a b : GI) : GI := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
/-- An integer multiple. -/
def smul (c : Int) (a : GI) : GI := ⟨c * a.re, c * a.im⟩
theorem mul_comm (a b : GI) : mul a b = mul b a := by
  cases a; cases b; simp only [mul, mk.injEq]; constructor <;> grind
theorem mul_assoc (a b c : GI) : mul (mul a b) c = mul a (mul b c) := by
  cases a; cases b; cases c; simp only [mul, mk.injEq]; constructor <;> grind
theorem mul_zero (a : GI) : mul a zero = zero := by
  cases a; simp only [mul, zero, mk.injEq]; constructor <;> grind
theorem zero_mul (a : GI) : mul zero a = zero := by
  cases a; simp only [mul, zero, mk.injEq]; constructor <;> grind
theorem add_zero (a : GI) : add a zero = a := by
  cases a; simp only [add, zero, mk.injEq]; constructor <;> grind
theorem zero_add (a : GI) : add zero a = a := by
  cases a; simp only [add, zero, mk.injEq]; constructor <;> grind
/-- The four-factor exchange (xw)(zy) = (xy)(zw), in the commutative ring of Gaussian integers. -/
theorem four_swap (x y z w : GI) : mul (mul x w) (mul z y) = mul (mul x y) (mul z w) := by
  cases x; cases y; cases z; cases w; simp only [mul, mk.injEq]; constructor <;> grind
theorem add_assoc (a b c : GI) : add (add a b) c = add a (add b c) := by
  cases a; cases b; cases c; simp only [add, mk.injEq]; constructor <;> grind
theorem add_add_add_comm (a b c d : GI) : add (add a b) (add c d) = add (add a c) (add b d) := by
  cases a; cases b; cases c; cases d; simp only [add, mk.injEq]; constructor <;> grind
theorem smul_zero (c : Int) : smul c zero = zero := by
  simp only [smul, zero, mk.injEq]; constructor <;> grind
theorem smul_add (c : Int) (a b : GI) : smul c (add a b) = add (smul c a) (smul c b) := by
  cases a; cases b; simp only [smul, add, mk.injEq]; constructor <;> grind
theorem smul_neg (c : Int) (a : GI) : smul (-c) a = neg (smul c a) := by
  cases a; simp only [smul, neg, mk.injEq]; constructor <;> grind
theorem neg_add (a b : GI) : neg (add a b) = add (neg a) (neg b) := by
  cases a; cases b; simp only [neg, add, mk.injEq]; constructor <;> grind
theorem neg_zero : neg zero = zero := by simp only [neg, zero, mk.injEq]; constructor <;> grind
def conj (a : GI) : GI := ⟨a.re, -a.im⟩
def normSq (a : GI) : Int := a.re * a.re + a.im * a.im
/-- The fourth root of unity i^k. -/
def ipow (k : Nat) : GI := match k % 4 with | 0 => one | 1 => I | 2 => ⟨-1, 0⟩ | _ => ⟨0, -1⟩
end GI

/-- Matrices as lists of rows. -/
abbrev Mat (α : Type) := List (List α)

namespace Mat
def get {α : Type} (z : α) (m : Mat α) (i j : Nat) : α := (m.getD i []).getD j z
def tabulate {α : Type} (n k : Nat) (f : Nat → Nat → α) : Mat α :=
  (List.range n).map (fun i => (List.range k).map (fun j => f i j))
def mulG (a b : Mat GI) : Mat GI :=
  let k := (b.getD 0 []).length
  a.map (fun row => (List.range k).map (fun j =>
    (List.zipWith (fun x i => GI.mul x (get GI.zero b i j)) row (List.range row.length)).foldl GI.add GI.zero))
def addG (a b : Mat GI) : Mat GI := List.zipWith (List.zipWith GI.add) a b
def subG (a b : Mat GI) : Mat GI := List.zipWith (List.zipWith GI.sub) a b
def scaleG (c : GI) (a : Mat GI) : Mat GI := a.map (·.map (GI.mul c ·))
def idG (n : Nat) : Mat GI := tabulate n n (fun i j => if i = j then GI.one else GI.zero)
def zeroG (n : Nat) : Mat GI := tabulate n n (fun _ _ => GI.zero)
def kronG (a b : Mat GI) : Mat GI :=
  let p := b.length
  let q := (b.getD 0 []).length
  tabulate (a.length * p) ((a.getD 0 []).length * q)
    (fun i j => GI.mul (get GI.zero a (i / p) (j / q)) (get GI.zero b (i % p) (j % q)))
def traceG (a : Mat GI) : GI := ((List.range a.length).map (fun i => get GI.zero a i i)).foldl GI.add GI.zero
def comm (a b : Mat GI) : Mat GI := subG (mulG a b) (mulG b a)
def acomm (a b : Mat GI) : Mat GI := addG (mulG a b) (mulG b a)
/-- Integer matrices. -/
def mulZ (a b : Mat Int) : Mat Int :=
  let k := (b.getD 0 []).length
  a.map (fun row => (List.range k).map (fun j =>
    (List.zipWith (fun x i => x * get 0 b i j) row (List.range row.length)).foldl (· + ·) 0))
def traceZ (a : Mat Int) : Int := ((List.range a.length).map (fun i => get 0 a i i)).foldl (· + ·) 0
def transposeZ (a : Mat Int) : Mat Int :=
  let k := (a.getD 0 []).length
  tabulate k a.length (fun i j => get 0 a j i)
def subZ (a b : Mat Int) : Mat Int := List.zipWith (List.zipWith (· - ·)) a b
def scaleZ (c : Int) (a : Mat Int) : Mat Int := a.map (·.map (c * ·))
/-- The trace pairing tr(A^T B) of real matrices. -/
def pairZ (a b : Mat Int) : Int := traceZ (mulZ (transposeZ a) b)
def applyG (a : Mat GI) (v : List GI) : List GI :=
  a.map (fun row => (List.zipWith GI.mul row v).foldl GI.add GI.zero)
def commG (a b : Mat GI) : Mat GI := subG (mulG a b) (mulG b a)
def isZeroG (a : Mat GI) : Bool := a.all (·.all (· == GI.zero))
end Mat

/-- Rationals as pairs (numerator, positive denominator), compared by cross-multiplication. -/
def qeq (a b : Int × Int) : Bool := decide (a.1 * b.2 = b.1 * a.2)
def qadd (a b : Int × Int) : Int × Int := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)
def qmul (a b : Int × Int) : Int × Int := (a.1 * b.1, a.2 * b.2)

/-- A list check `l.all f` from its first n entries' and the rest's. With it a large finite check is split into kernel
decisions of bounded size, each a theorem of its own, and reassembled with no further computation. -/
theorem all_of_take_drop {α : Type} (n : Nat) (l : List α) (f : α → Bool)
    (h1 : (l.take n).all f = true) (h2 : (l.drop n).all f = true) : l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

/-- Two lists agree under `==` when their first n entries do and the rest do (for a lawful `==`). -/
theorem beq_of_take_drop {α : Type} [BEq (List α)] [LawfulBEq (List α)] (n : Nat) (X Y : List α)
    (h1 : (X.take n == Y.take n) = true) (h2 : (X.drop n == Y.drop n) = true) : (X == Y) = true := by
  rw [beq_iff_eq] at h1 h2 ⊢
  rw [← List.take_append_drop n X, ← List.take_append_drop n Y, h1, h2]

/-! # The parts' number systems and matrix types

Each in the namespace of the part that first used it, so every name is unchanged: Z[zeta_12] and the matrices over it
(`QM.Cyc`, `QM.CMat`, Part I's, also Parts K's and L's numbers); 2 x 2 matrices over Z[i] (`Spacetime.M2`, Part J's,
also Part N's); Part N's 2 x 2 operations and Pauli matrices, and its 4 x 4 block matrices (`Walk.M4`); and
Z[sqrt 2, sqrt 3] (`Values.R4`, Part F's). Part 0's GI and Mat are above. None of these types is another: Z[i] lies in
Z[zeta_12] but `GI` and `Cyc` are distinct types, and `M2` (a structure over GI) is not `Mat GI` (lists of rows). -/

namespace QM

/-! ## Z[zeta_12], and matrices over it (Part I) -/

/-- Z[zeta], zeta a primitive twelfth root of unity: a + b zeta + c zeta^2 + d zeta^3, with zeta^4 = zeta^2 - 1. -/
structure Cyc where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

namespace Cyc
def zero : Cyc := ⟨0, 0, 0, 0⟩
def one : Cyc := ⟨1, 0, 0, 0⟩
def ofInt (n : Int) : Cyc := ⟨n, 0, 0, 0⟩
def add (x y : Cyc) : Cyc := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
/-- The product: the polynomials' product, reduced by zeta^4 = zeta^2 - 1, zeta^5 = zeta^3 - zeta, zeta^6 = -1. -/
def mul (x y : Cyc) : Cyc :=
  let p0 := x.a * y.a
  let p1 := x.a * y.b + x.b * y.a
  let p2 := x.a * y.c + x.b * y.b + x.c * y.a
  let p3 := x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a
  let p4 := x.b * y.d + x.c * y.c + x.d * y.b
  let p5 := x.c * y.d + x.d * y.c
  let p6 := x.d * y.d
  ⟨p0 - p4 - p6, p1 - p5, p2 + p4, p3 + p5⟩
/-- Complex conjugation: zeta to its inverse, zeta - zeta^3. -/
def conj (x : Cyc) : Cyc := ⟨x.a + x.c, x.b, -x.c, -x.b - x.d⟩
/-- zeta^n. -/
def zpow : Nat → Cyc
  | 0 => one
  | n + 1 => mul ⟨0, 1, 0, 0⟩ (zpow n)
/-- e^(2 pi i k/s), for s dividing twelve. -/
def root (s k : Nat) : Cyc := zpow ((12 / s * k) % 12)
def sum (xs : List Cyc) : Cyc := xs.foldl add zero
end Cyc

/-- Matrices over Z[zeta], as lists of rows (Part 0's `Mat`). -/
abbrev CMat := Mat Cyc

def get (m : CMat) (i j : Nat) : Cyc := Mat.get Cyc.zero m i j
def cols (m : CMat) : Nat := (m.getD 0 []).length
def mmul (a b : CMat) : CMat :=
  Mat.tabulate a.length (cols b) (fun i j => Cyc.sum ((List.range (cols a)).map fun k => Cyc.mul (get a i k) (get b k j)))
/-- The conjugate transpose. -/
def adj (a : CMat) : CMat := Mat.tabulate (cols a) a.length (fun i j => Cyc.conj (get a j i))
def transpose (a : CMat) : CMat := Mat.tabulate (cols a) a.length (fun i j => get a j i)
def ident (n : Nat) : CMat := Mat.tabulate n n (fun i j => if i = j then Cyc.one else Cyc.zero)
def scale (c : Int) (a : CMat) : CMat := a.map (·.map (Cyc.mul (Cyc.ofInt c)))
def addM (a b : CMat) : CMat := List.zipWith (List.zipWith Cyc.add) a b
def zeroM (n k : Nat) : CMat := Mat.tabulate n k (fun _ _ => Cyc.zero)
/-- A matrix's entries in one list, row by row. -/
def vec (a : CMat) : List Cyc := a.flatMap id
/-- <u, v>, antilinear in u. -/
def inner (u v : List Cyc) : Cyc := Cyc.sum (List.zipWith (fun x y => Cyc.mul (Cyc.conj x) y) u v)
/-- |u><v|. -/
def outer (u v : List Cyc) : CMat := u.map (fun x => v.map (fun y => Cyc.mul x (Cyc.conj y)))
def sumM (n : Nat) (ms : List CMat) : CMat := ms.foldl addM (zeroM n n)

end QM

namespace Spacetime

/-! ## 2 x 2 matrices over the Gaussian integers (Part J) -/

/-- 2 x 2 matrices over the Gaussian integers, [[a, b], [c, d]]. -/
structure M2 where
  a : GI
  b : GI
  c : GI
  d : GI

namespace M2
def mul (P Q : M2) : M2 :=
  ⟨GI.add (GI.mul P.a Q.a) (GI.mul P.b Q.c), GI.add (GI.mul P.a Q.b) (GI.mul P.b Q.d),
   GI.add (GI.mul P.c Q.a) (GI.mul P.d Q.c), GI.add (GI.mul P.c Q.b) (GI.mul P.d Q.d)⟩
/-- The conjugate transpose. -/
def adj (P : M2) : M2 := ⟨GI.conj P.a, GI.conj P.c, GI.conj P.b, GI.conj P.d⟩
def transpose (P : M2) : M2 := ⟨P.a, P.c, P.b, P.d⟩
def neg (P : M2) : M2 := ⟨GI.neg P.a, GI.neg P.b, GI.neg P.c, GI.neg P.d⟩
def smul (s : GI) (P : M2) : M2 := ⟨GI.mul s P.a, GI.mul s P.b, GI.mul s P.c, GI.mul s P.d⟩
def det (P : M2) : GI := GI.sub (GI.mul P.a P.d) (GI.mul P.b P.c)
end M2

end Spacetime

namespace Walk

open Spacetime (M2)

/-! ## 2 x 2 matrices: sums, scalars, and the Pauli matrices -/

def gi (n : Int) : GI := GI.ofInt n
def iI (n : Int) : GI := ⟨0, n⟩
def m2 (a b c d : GI) : M2 := ⟨a, b, c, d⟩
def add2 (P Q : M2) : M2 := ⟨GI.add P.a Q.a, GI.add P.b Q.b, GI.add P.c Q.c, GI.add P.d Q.d⟩
def sc2 (x : GI) (P : M2) : M2 := M2.smul x P
def zero2 : M2 := ⟨GI.zero, GI.zero, GI.zero, GI.zero⟩
def one2 : M2 := ⟨GI.one, GI.zero, GI.zero, GI.one⟩
def pX : M2 := ⟨GI.zero, GI.one, GI.one, GI.zero⟩
def pY : M2 := ⟨GI.zero, ⟨0, -1⟩, ⟨0, 1⟩, GI.zero⟩
def pZ : M2 := ⟨GI.one, GI.zero, GI.zero, ⟨-1, 0⟩⟩
/-- b.sigma for a real vector b. -/
def sdot (b1 b2 b3 : Int) : M2 := add2 (sc2 (gi b1) pX) (add2 (sc2 (gi b2) pY) (sc2 (gi b3) pZ))
def tr2 (P : M2) : GI := GI.add P.a P.d

/-! ## 4 x 4 matrices on the docks times the spin, as 2 x 2 blocks of spin matrices -/

/-- [[ket-ket, ket-bra], [bra-ket, bra-bra]], each block a 2 x 2 matrix on the spin. -/
structure M4 where
  kk : M2
  kb : M2
  bk : M2
  bb : M2

namespace M4
def mul (P Q : M4) : M4 :=
  ⟨add2 (M2.mul P.kk Q.kk) (M2.mul P.kb Q.bk), add2 (M2.mul P.kk Q.kb) (M2.mul P.kb Q.bb),
   add2 (M2.mul P.bk Q.kk) (M2.mul P.bb Q.bk), add2 (M2.mul P.bk Q.kb) (M2.mul P.bb Q.bb)⟩
def add (P Q : M4) : M4 := ⟨add2 P.kk Q.kk, add2 P.kb Q.kb, add2 P.bk Q.bk, add2 P.bb Q.bb⟩
def sc (x : GI) (P : M4) : M4 := ⟨sc2 x P.kk, sc2 x P.kb, sc2 x P.bk, sc2 x P.bb⟩
def adj (P : M4) : M4 := ⟨P.kk.adj, P.bk.adj, P.kb.adj, P.bb.adj⟩
def one : M4 := ⟨one2, zero2, zero2, one2⟩
/-- D (x) S: a dock matrix D times a spin matrix S. -/
def kron (D S : M2) : M4 := ⟨sc2 D.a S, sc2 D.b S, sc2 D.c S, sc2 D.d S⟩
end M4

end Walk

namespace Values

/-! ## Z[sqrt 2, sqrt 3] (Part F) -/

/-- Z[sqrt 2, sqrt 3]: the number a + b sqrt 2 + c sqrt 3 + d sqrt 6. -/
structure R4 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr

namespace R4
def ofInt (n : Int) : R4 := ⟨n, 0, 0, 0⟩
def add (x y : R4) : R4 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def smul (k : Int) (x : R4) : R4 := ⟨k * x.a, k * x.b, k * x.c, k * x.d⟩
/-- The product, with sqrt 2 sqrt 3 = sqrt 6, sqrt 2 sqrt 6 = 2 sqrt 3, sqrt 3 sqrt 6 = 3 sqrt 2. -/
def mul (x y : R4) : R4 :=
  ⟨x.a * y.a + 2 * x.b * y.b + 3 * x.c * y.c + 6 * x.d * y.d,
   x.a * y.b + x.b * y.a + 3 * (x.c * y.d + x.d * y.c),
   x.a * y.c + x.c * y.a + 2 * (x.b * y.d + x.d * y.b),
   x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b⟩
def cube (x : R4) : R4 := mul x (mul x x)
end R4

end Values

end ChainTheory
