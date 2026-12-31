import ChainTheory.Frames

/- ChainTheory.Steps: Part S, open networks, the scheme's constants, ways, swaps that share nothing.
   Checks Sec. S15 (Couplings), Sec. S20 (Quarks), Sec. S6 (Histories), and Sec. S11 (Particles). -/

set_option autoImplicit false

namespace ChainTheory
namespace Steps

open Lean.Grind
open Rules (sum sum_add sum_mul sum_congr sum_comm sum_const sum_one num)

/-! ## What an open network leaves (Lemma "What an open network leaves" (i), (ii)) -/

section
variable {K : Type} [Field K]
/-- Lemma "What an open network leaves" (i), at rest: the open states' field has a part u that does not move and a part t that does. With
the energy l^2 u^2/2 + k u E - (l^2 - q^2) t^2/2 + k' t E (twice it here), each at its own value (the equations hu and ht), what is left is
E^2 times -A + B l^2/(l^2 - q^2) with A = k^2/l^2 and B = k'^2/l^2, and A and B are squares over a square. The Lagrangian itself, and that
no other step fits, rest on the paper. -/
theorem open_at_rest (l2 q2 k k' E u t : K) (hl : l2 ≠ 0) (hq : l2 - q2 ≠ 0)
    (hu : l2 * u + k * E = 0) (ht : (l2 - q2) * t = k' * E) :
    l2 * (u * u) + 2 * (k * u * E) - (l2 - q2) * (t * t) + 2 * (k' * t * E)
      = (-(k * k * l2⁻¹) + k' * k' * l2⁻¹ * (l2 * (l2 - q2)⁻¹)) * (E * E) := by
  have eu : u = -(k * E) * l2⁻¹ := by grind
  have et : t = k' * E * (l2 - q2)⁻¹ := by grind
  generalize hD : l2 - q2 = D at *
  subst eu; subst et; grind

/-- (ii): with B none (k' = 0), the move is -A at every q; the other part is then left alone (t = 0 solves its equation). -/
theorem never_open (l2 q2 k : K) : -(k * k * l2⁻¹) + 0 * 0 * l2⁻¹ * (l2 * (l2 - q2)⁻¹) = -(k * k * l2⁻¹) := by grind
end

/-! ## The scheme's constants (Lemma "The scheme at every order" (i)) -/

section
variable {K : Type} [CommRing K]
/-- Lemma "The scheme at every order" (i), the first two orders. A second set of counts is C' = (1 + k s) C + e + f/C2 + ..., with C = 1/g^2
of one force and C2 that of another, whose slopes are s C + b + c/C2 and s C2 + ... . If the new set has slopes of the same kind (s by the
count's own dimension alone), the terms with one s say k b = e and k c - 2 f = -k2 c. So the shift is k b, a change of scale, and twice the
constant beside g2^2 is c (k + k2). That all later orders follow is 't Hooft's and the paper's. -/
theorem scheme_constants (k k2 b c e f : K) (h1 : k * b - e = 0) (h2 : k * c - 2 * f = -(k2 * c)) :
    e = k * b ∧ 2 * f = c * (k + k2) := by
  constructor <;> grind
end

/-! ## Ways, and swaps that share nothing (Lemmas "Passed or asked" (ii), "A turn counts its ways", and "What two swaps share" (i)) -/

section
variable {K : Type} [CommRing K]
/-- Lemma "Passed or asked" (ii) and Lemma "A turn counts its ways" (i), one side: n ways O_1 .. O_n whose means <O_j* O_k> are one for j =
k and none otherwise (`QM.outcomes_orthogonal` for the pairs of a link), summed as amplitudes, bring the number n, whatever the phase that a
way has of its own (O_k times u_k, with u_k* u_k = 1). -/
theorem ways_add (n : Nat) (G : Fin n → Fin n → K) (orth : ∀ j k, G j k = if k = j then 1 else 0) (u v : Fin n → K)
    (phase : ∀ k, v k * u k = 1) : sum n (fun j => sum n fun k => v j * u k * G j k) = num n := by
  have h : ∀ j, sum n (fun k => v j * u k * G j k) = 1 := by
    intro j
    rw [sum_one n j _ (fun k hk => by rw [orth, ite_eq_right hk]; grind), orth, ite_eq_left rfl, phase]; grind
  rw [sum_congr h, sum_const]; grind

/-- Lemma "What two swaps share" (i): in a state that is a product of two parts, with an answer E on the one and F on the other, the chance
of both is the product of the two chances (r and s the parts' states, all of any size). -/
theorem share_nothing (n m : Nat) (E r : Fin n → Fin n → K) (F s : Fin m → Fin m → K) :
    sum n (fun i => sum m fun j => sum n fun i' => sum m fun j' => (E i i' * F j j') * (r i' i * s j' j))
      = sum n (fun i => sum n fun i' => E i i' * r i' i) * sum m (fun j => sum m fun j' => F j j' * s j' j) := by
  have h1 : ∀ i j, sum n (fun i' => sum m fun j' => (E i i' * F j j') * (r i' i * s j' j))
      = sum n (fun i' => E i i' * r i' i) * sum m (fun j' => F j j' * s j' j) := by
    intro i j
    have h2 : ∀ i', sum m (fun j' => (E i i' * F j j') * (r i' i * s j' j))
        = sum m (fun j' => F j j' * s j' j) * (E i i' * r i' i) := by
      intro i'
      have : ∀ j', (E i i' * F j j') * (r i' i * s j' j) = (E i i' * r i' i) * (F j j' * s j' j) := fun j' => by grind
      rw [sum_congr this, sum_mul]; grind
    rw [sum_congr h2, sum_mul]; grind
  have h3 : ∀ i, sum m (fun j => sum n fun i' => sum m fun j' => (E i i' * F j j') * (r i' i * s j' j))
      = sum m (fun j => sum m fun j' => F j j' * s j' j) * sum n (fun i' => E i i' * r i' i) := by
    intro i; rw [sum_congr (h1 i), sum_mul]; grind
  rw [sum_congr h3, sum_mul]; grind
end

/-! ## The two ways of a turn (Lemma "A turn at a full qutrit" (iii)), and three dark rings (Lemma "One core ring") -/

section
variable {K : Type} [CommRing K]
/-- Lemma "A turn at a full qutrit" (iii): with the chances p and 1 - p of the two ways and the coherence c (c' its conjugate), the chance
of the end i is (1 + 2 Re c w^2i)/3. The three are alike only if c is none (three times it), and such a state is pure, p^2 + (1 - p)^2 = 1,
only if p (1 - p) is none (twice it). -/
theorem even_ends (w c c' p : K) (hw : 1 + w + w * w = 0) (h1 : c + c' = c * (w * w) + c' * w)
    (h2 : c + c' = c * w + c' * (w * w)) : 3 * c = 0 ∧ 3 * c' = 0
      ∧ (p * p + (1 - p) * (1 - p) = 1 → 2 * (p * (1 - p)) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : 3 * (c + c') = 0 := by grind
    have e : w * (c * w + c' * (w * w)) = c * (w * w) + c' := by grind
    have h3 : c * (w * w) + c' = w * (c + c') := by rw [h2]; grind
    grind
  · have e : w * (c * (w * w) + c' * w) = c + c' * (w * w) := by grind
    have h3 : c + c' * (w * w) = w * (c + c') := by rw [h1]; grind
    grind
  · intro h; grind
end

/-- Lemma "One core ring", the count in its proof: three ways between two sites, each run through in one of two senses, make three
rings of two ways each. A ring runs round if its two ways run opposite ways. Two of the three rings do, or none, and never
one alone. (`other_cores` checks the rest of the proof on the two networks.) -/
theorem three_ways : ∀ a b c : Bool, let runs := [a != b, b != c, a != c].filter id
    runs.length = 0 ∨ runs.length = 2 := by decide

/-- Lemma "No way in", the ranks: no pair passes a qutrit of the qutrit net (2 + 2 < 3 + 2) or the relic's ququart (2 + 2 < 4 + 2), by `s +
s' at least d + 2` (Corollary "Passage"). The rest of the lemma is not checked here. -/
theorem no_way_in_ranks : 2 + 2 < 3 + 2 ∧ 2 + 2 < 4 + 2 := by decide

/-! ## Two operators at one site (Lemmas "An order is an end" and "Two operators at one site") -/

section
variable {K : Type} [CommRing K]
/-- Lemma "An order is an end" (i), (ii) and Lemma "Two operators at one site" (i), at a qubit: on epsilon, as a matrix e = [[0, 1], [-1,
0]] (rows: the first end), A at the first end and B at the second make A e B^T, and with Tr B = 0 this is -A B e, the one operator -AB at
the first end; with Tr A = 0 it is -e (BA)^T, the operator -BA at the second. With A one, an operator at one end is minus the operator at
the other. -/
theorem order_end_qubit (a b c d a' b' c' d' : K) (h : a + d = 0) (h' : a' + d' = 0) :
    -- (A e B^T)_ij, then -(A B e)_ij and -(e (B A)^T)_ij, for ij = 00, 01, 10, 11
    (a * b' - b * a' = b * d' + a * b' ∧ a * d' - b * c' = -(a * a' + b * c')
      ∧ c * b' - d * a' = c * b' + d * d' ∧ c * d' - d * c' = -(c * a' + d * c'))
    ∧ (a * b' - b * a' = -(a' * b + b' * d) ∧ a * d' - b * c' = -(c' * b + d' * d)
      ∧ c * b' - d * a' = a' * a + b' * c ∧ c * d' - d * c' = c' * a + d' * c) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> grind

/-- Lemma "An order is an end" (iii) and Lemma "A turn at a full qutrit" (v) at a qutrit: an exchange of two ends turns the way round, the
step's value w into w*. -/
theorem exchange_turns (w : K) (hw : 1 + w + w * w = 0) (g : Lines.T3 K) (hg : ∀ i j k, g j k i = w * g i j k)
    (i j k : Fin 3) : Lines.swap12 g j k i = w * w * Lines.swap12 g i j k := by
  have h1 := hg k j i
  have e1 : w * w * w = 1 := by grind
  simp only [Lines.swap12]
  calc g k j i = (w * w * w) * g k j i := by rw [e1]; grind
    _ = w * w * (w * g k j i) := by grind
    _ = w * w * g j i k := by rw [h1]

/-- (v), complex conjugation, entered as a map `bar` that keeps products and takes w to w*: it turns the way round as well. -/
theorem mirror_turns (w : K) (bar : K → K) (hm : ∀ x y, bar (x * y) = bar x * bar y) (hb : bar w = w * w) (g : Lines.T3 K)
    (hg : ∀ i j k, g j k i = w * g i j k) (i j k : Fin 3) : bar (g j k i) = w * w * bar (g i j k) := by rw [hg, hm, hb]
/-- So no state of one way is its own mirror image: what has both values, w and w*, under the step is zero, where 3 is no zero. -/
theorem no_two_ways (w : K) (hw : 1 + w + w * w = 0) (three : ∀ x : K, 3 * x = 0 → x = 0) (g : Lines.T3 K)
    (h1 : ∀ i j k, g j k i = w * g i j k) (h2 : ∀ i j k, g j k i = w * w * g i j k) (i j k : Fin 3) : g i j k = 0 := by
  have a := h1 i j k; have b := h2 i j k
  refine three _ ?_
  have c : (w - w * w) * g i j k = 0 := by grind
  have d : (w - w * w) * (w - w * w) = -3 := by grind
  have e : (w - w * w) * ((w - w * w) * g i j k) = 0 := by rw [c]; grind
  grind
end

open QM (Cyc CMat)
open Lines (letters d3 epsWords)
/-- The state that A at the first end and B at the second leave of epsilon, on the 27 words. -/
def twoOn (A B : CMat) : Nat → Nat → Nat → Cyc := fun i j k =>
  Cyc.sum (epsWords.map fun y => if y.1.2.2 = k then
    Cyc.mul (Cyc.ofInt y.2) (Cyc.mul (QM.get A i y.1.1) (QM.get B j y.1.2.1)) else Cyc.zero)
/-- Six times the mean of a step from each end to the next, in the sense from A to B. -/
def stepMean (A B : CMat) : Cyc :=
  let s := twoOn A B
  Cyc.sum ((List.range 27).map fun n => let i := n / 9; let j := n / 3 % 3; let k := n % 3
    Cyc.mul (Cyc.conj (s i j k)) (s j k i))

/-- `two_letters_step` for one operator A = X^a Z^b at the first end: its six partners that do not commute with it. -/
def twoLettersFrom (p : Nat × Nat) : Bool := letters.all fun q =>
  let e := (p.2 * q.1 + 2 * p.1 * q.2) % 3
  e == 0 || stepMean (d3 p.1 p.2) (d3 q.1 q.2) == Cyc.add (Cyc.ofInt 3) (Cyc.mul (Cyc.ofInt 3) (Cyc.root 3 e))
theorem two_letters_step_0 : (letters.take 2).all twoLettersFrom = true := by decide +kernel
theorem two_letters_step_1 : ((letters.drop 2).take 2).all twoLettersFrom = true := by decide +kernel
theorem two_letters_step_2 : (((letters.drop 2).drop 2).take 2).all twoLettersFrom = true := by decide +kernel
theorem two_letters_step_3 : (((letters.drop 2).drop 2).drop 2).all twoLettersFrom = true := by decide +kernel
theorem two_letters_alike : (letters.all fun p => stepMean (d3 p.1 p.2) (d3 p.1 p.2) == Cyc.ofInt (-3)) = true := by decide +kernel
theorem two_letters_undone : (letters.all fun p => stepMean (d3 p.1 p.2) (d3 (2 * p.1 % 3) (2 * p.2 % 3)) == Cyc.ofInt 6) = true := by
  decide +kernel

/-- Lemma "Two operators at one site" (ii), (iii), the means: for all 48 ordered pairs of operators with A B = l B A and l not one, the step
in the sense from A to B has the mean (1 + l)/2; for the 8 pairs of like operators, which commute and do not undo each other, -1/2; and for
the 8 that undo each other it is one, as on epsilon without an operator. -/
theorem two_letters_step :
    letters.all twoLettersFrom = true
    ∧ (letters.all fun p => stepMean (d3 p.1 p.2) (d3 p.1 p.2) == Cyc.ofInt (-3)) = true
    ∧ (letters.all fun p => stepMean (d3 p.1 p.2) (d3 (2 * p.1 % 3) (2 * p.2 % 3)) == Cyc.ofInt 6) = true :=
  ⟨all_of_take_drop 2 _ _ two_letters_step_0 (all_of_take_drop 2 _ _ two_letters_step_1
    (all_of_take_drop 2 _ _ two_letters_step_2 two_letters_step_3)), two_letters_alike, two_letters_undone⟩

/-! ## A change of scheme takes away every later order (Lemma "A mass without a scheme" (ii)) -/

section
variable {K : Type} [Field K]
/-- Sum of l_(i+1) c_i over a list. -/
def against (l : Nat → K) : List K → Nat → K
  | [], _ => 0
  | c :: cs, i => l (i + 1) * c + against l cs (i + 1)
/-- The orders 0 .. n of a factor 1 + k_1 a + k_2 a^2 + ..., the last first: k_(n+1) = -(l_1 k_n + l_2 k_(n-1) + ... +
l_(n+1))/(n+1). -/
def orders (l : Nat → K) : Nat → List K
  | 0 => [1]
  | n + 1 => (-(against l (orders l n) 0) * (num (n + 1))⁻¹) :: orders l n
def order (l : Nat → K) (n : Nat) : K := (orders l n).headD 0

/-- Lemma "A mass without a scheme" (ii), order by order: let the slope of ln m in ln a be 4/9 + l_1 a + l_2 a^2 + ... . The factor F of
`orders` starts with one and adds a F'/F to the slope. Here a F' + (l_1 a + l_2 a^2 + ...) F has no order n + 1, for every n, so what the
factor adds takes away every order but the first, 4/9. The next order alone asks for k_1 = -l_1, as the paper's proof says. -/
theorem scheme_takes_all (l : Nat → K) (n : Nat) (h : (num (n + 1) : K) ≠ 0) :
    num (n + 1) * order l (n + 1) + against l (orders l n) 0 = 0 := by
  simp only [order, orders, List.headD_cons]; grind
theorem scheme_first (l : Nat → K) : order l 0 = 1 ∧ order l 1 = - l 1 := by
  constructor
  · simp [order, orders]
  · have h1 : (num 1 : K) = 1 := by simp only [num]; grind
    simp only [order, orders, against, List.headD_cons, h1]; grind
end

section
variable {K : Type} [CommRing K]
/-- Lemma "A mass without a scheme" (i), on series: a product of series starts with the product of the starts. So factors that start with
one, as those between two schemes do, leave the start m* of m a^(-4/9). -/
def times (f g : Nat → K) : Nat → K := fun n => sum (n + 1) fun i => f i.val * g (n - i.val)
theorem start_kept (M F G : Nat → K) (hF : F 0 = 1) (hG : G 0 = 1) : times (times M F) G 0 = M 0 := by
  simp only [times, sum]; simp [hF, hG]; grind

/-- Lemma "Once to a hop" (iii), pairs that nothing ties to one another: with q (1 + N) = N, a hop finds a pair with the chance N (1 - q) =
q, and both are one half at N = 1 alone. -/
theorem untied (N q : K) (h : q * (1 + N) = N) : N * (1 - q) = q ∧ (2 * q = 1 → N = 1) := by
  constructor
  · grind
  · intro h2; grind

/-- Lemma "How the directions come in" (i): the way back is P = w/T^2 up to a number, so with L the slope of ln w in ln T, that of ln P is L
- 2, and the trace of the metric, -2 times it, is D = 4 - 2 L; a weight w = T^s gives 4 - 2 s. -/
theorem directions_from_slope (L : K) : -2 * (L - 2) = 4 - 2 * L := by grind
end

section
variable {K : Type} [CommRing K]
/-- Lemma "One record, one question" (i) for a pair of any d levels: A at the one end and B at the other, on the full pair (entries one
where the levels agree), are the one operator A B^T at the first. -/
theorem one_letter_any (d : Nat) (A B : Fin d → Fin d → K) (i j : Fin d) :
    sum d (fun p => sum d fun q => A i p * B j q * (if p = q then 1 else 0)) = sum d (fun p => A i p * B j p) := by
  apply sum_congr; intro p
  rw [sum_one d p _ (fun q hq => by rw [ite_eq_right (fun e => hq e.symm)]; grind), ite_eq_left rfl]; grind
end

/-! ## The two other one-core networks (Lemma "One core ring") -/

/-- A network by its links, each from one site to another; the sites 0 .. 3 are the three qutrits and the ququart, the rest are the qubits
of the two measured docks and of the dark doublet. A ring is a list of links, each with the sense in which the ring runs through it. -/
structure Core where
  links : List (Nat × Nat)
  docks : List Nat
  rings : List (List (Nat × Bool))
/-- The ququart (3) joined to two qutrits, 0 and 1; the docks hang from the qutrit 2 and from the ququart. -/
def coreTwo : Core := ⟨[(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 4), (3, 5), (3, 6)], [2, 3],
  [[(0, true), (2, true), (1, false)], [(0, true), (4, true), (3, false)], [(1, true), (2, false), (4, true), (3, false)]]⟩
/-- The ququart joined to all three qutrits; the docks hang from the qutrits 0 and 2, the dark doublet from the ququart. -/
def coreThree : Core := ⟨[(0, 3), (1, 3), (2, 3), (0, 1), (1, 2), (0, 4), (2, 5), (3, 6)], [0, 2],
  [[(1, false), (3, false), (0, true)], [(1, false), (4, true), (2, true)], [(0, false), (3, true), (4, true), (2, true)]]⟩
/-- The sense of link i in the orientation n (its bits): `true` as listed. -/
def sense (n i : Nat) : Bool := n / 2 ^ i % 2 == 1
/-- Every site is as balanced as its links allow: its ket ends less its bra ends are 0, or +-1 if it has an odd number. -/
def balanced (c : Core) (n : Nat) : Bool := (List.range 7).all fun s =>
  let ends := (List.range 8).flatMap fun i => let l := c.links.getD i (9, 9)
    (if l.1 = s then [if sense n i then (1 : Int) else -1] else []) ++ (if l.2 = s then [if sense n i then (-1 : Int) else 1] else [])
  (ends.foldl (· + ·) 0).natAbs == ends.length % 2
/-- A ring runs round one way or the other. -/
def runs (n : Nat) (r : List (Nat × Bool)) : Bool := r.all (fun p => sense n p.1 == p.2) || r.all (fun p => sense n p.1 != p.2)
def corner (c : Core) (r : List (Nat × Bool)) (s : Nat) : Bool := r.any fun p => let l := c.links.getD p.1 (9, 9); l.1 == s || l.2 == s

/-- Lemma "One core ring", the check in its proof, on the two networks beside E: each has 44 orientations in which every site is as balanced
as its links allow, and whenever one of its three dark rings runs round, one that runs has no corner for one of the two docks. So on neither
network does every running ring give the charge. (The rings close: each ends where it begins. Not checked: that there are three such
networks and no more, their ways, and the two particles of network E.) -/
theorem other_cores : [coreTwo, coreThree].all (fun c =>
    let os := (List.range 256).filter (balanced c)
    os.length == 44 && os.all (fun n => !(c.rings.any (runs n)) ||
      c.rings.any fun r => runs n r && c.docks.any fun s => !corner c r s)) = true := by decide +kernel
/-- The listed rings are closed walks: each link starts where the one before it ends. -/
theorem rings_close : [coreTwo, coreThree].all (fun c => c.rings.all fun r =>
    let ends := r.map fun p => let l := c.links.getD p.1 (9, 9); if p.2 then l else (l.2, l.1)
    (List.range r.length).all fun k => (ends.getD k (9, 9)).2 == (ends.getD ((k + 1) % r.length) (8, 8)).1) = true := by decide +kernel

/-! ## A cut that nothing records (Lemma "What two swaps share" (ii)); a flip found on bras; one kind of node for the other -/

section
variable {K : Type} [CommRing K]
open Lines (s3 mul disp dispAdj unrecorded_link)
/-- Lemma "What two swaps share" (ii) at a (3, 3) link of the cut: let a line go over the link with the label W = X^a Z^b, a and b the
amplitudes on its two sides (a', b' those of the bra). Summed over the nine labels, which nothing records, the state is a product of the two
sides, so by `share_nothing` the two answers share nothing. For a cut of several links, sum one after another. -/
theorem cut_is_product (w : K) (hw : 1 + w + w * w = 0) (a a' b b' : Fin 3 → K) :
    (s3 fun x => s3 fun y => (s3 fun p => s3 fun q => a p * disp w x y p q * b q)
      * (s3 fun p => s3 fun q => a' p * dispAdj w x y q p * b' q)) = 3 * (s3 fun p => a p * a' p) * (s3 fun q => b q * b' q) := by
  -- the two amplitudes of one label are the entries of W A W* for the matrix A = b b'
  have one_label : ∀ D E : Lines.M3 K, (s3 fun p => s3 fun q => a p * D p q * b q) * (s3 fun p => s3 fun q => a' p * E q p * b' q)
      = s3 fun i => s3 fun j => a i * a' j * mul (mul D (fun p q => b p * b' q)) E i j := by
    intro D E; simp only [mul, s3]; grind
  have inward : ∀ M : Fin 3 → Fin 3 → Lines.M3 K, (s3 fun x => s3 fun y => s3 fun i => s3 fun j => a i * a' j * M x y i j)
      = s3 fun i => s3 fun j => a i * a' j * (s3 fun x => s3 fun y => M x y i j) := by
    intro M; simp only [s3]; grind
  simp only [one_label]
  rw [inward (fun x y => mul (mul (disp w x y) (fun p q => b p * b' q)) (dispAdj w x y))]
  simp only [unrecorded_link w hw]
  simp [s3, Lines.tr, Lines.one]; grind
end

open Lines (pairs2 e2) in
/-- Lemma "A flip is a swap with its $W$" (ii): a ket a to a bra b with the turn U, a ket c to a bra d with the turn V, and a swap that
finds the two bras as epsilon W leave on the two kets U (epsilon W) V^T, a whole pair, for all 64 choices. -/
theorem flip_on_bras :
    (pairs2.all fun U => pairs2.all fun V => pairs2.all fun W =>
      let P := QM.mmul (QM.mmul U (QM.mmul e2 W)) (QM.transpose V)
      QM.mmul P (QM.adj P) == QM.ident 2) = true := by decide +kernel

/-- Lemma "Where a row ends" (iii), one kind for the other: with `true` for a ququart and `false` for two qutrits at each node of any nets,
putting every one in the other's place leaves the nodes, so the rows outside, and takes the number of the one kind into that of the
other. -/
theorem trade (nodes : List Bool) : (nodes.map (!·)).length = nodes.length
    ∧ (nodes.map (!·)).count true = nodes.count false ∧ (nodes.map (!·)).count false = nodes.count true := by
  refine ⟨by simp, ?_, ?_⟩ <;> induction nodes with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all

end Steps
end ChainTheory
