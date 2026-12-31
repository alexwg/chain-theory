import ChainTheory.Records

/- ChainTheory.Kept: Part S, what is kept where nothing records a turn, and what a slow mode meets of a network.
   Checks the paper's Theorem "Conservation", Lemma "Coupling of the ticks", and Proposition "Equivalence", and Lemma "Coupling at the ends" of Sec. S14. -/

set_option autoImplicit false

namespace ChainTheory
namespace Kept

open Lean.Grind
open Rules (sum sum_zero sum_mul sum_congr sum_const sum_one sum_add sum_comm num)

/-! ## A swap whose turn nothing records (Theorem "Conservation", (i)) -/

section
variable {K : Type} [CommRing K] {n : Nat}

/-- The swap P between the states x and y, turned by k steps: w is the phase of one step at q = 1, and w' undoes it. -/
def turned (w w' : K) (q : Fin n → Nat) (P : Fin n → Fin n → K) (k : Nat) : Fin n → Fin n → K := fun x y =>
  w ^ (k * q x) * P x y * w' ^ (k * q y)

theorem pow_add (a : K) (m : Nat) : ∀ k : Nat, a ^ (m + k) = a ^ m * a ^ k
  | 0 => by rw [Semiring.pow_zero]; grind
  | k + 1 => by rw [← Nat.add_assoc, Semiring.pow_succ, pow_add a m k, Semiring.pow_succ]; grind
theorem pow_mul (a : K) (m : Nat) : ∀ k : Nat, a ^ (k * m) = (a ^ m) ^ k
  | 0 => by rw [Nat.zero_mul, Semiring.pow_zero, Semiring.pow_zero]
  | k + 1 => by rw [Nat.succ_mul, pow_add, pow_mul a m k, Semiring.pow_succ]
theorem mul_pow (a b : K) : ∀ k : Nat, (a * b) ^ k = a ^ k * b ^ k
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.pow_zero]; grind
  | k + 1 => by rw [Semiring.pow_succ, mul_pow a b k, Semiring.pow_succ, Semiring.pow_succ]; grind
theorem one_pow : ∀ k : Nat, (1 : K) ^ k = 1
  | 0 => Semiring.pow_zero 1
  | k + 1 => by rw [Semiring.pow_succ, one_pow k]; grind
theorem sum_last : ∀ (N : Nat) (f : Nat → K), sum (N + 1) (fun k => f k) = sum N (fun k => f k) + f N
  | 0, f => by simp only [sum]; grind
  | N + 1, f => by
    have h := sum_last N (fun k => f (k + 1))
    have e : ∀ M (g : Nat → K), sum (M + 1) (fun k => g k) = g 0 + sum M (fun k => g (k + 1)) := fun M g => rfl
    rw [e (N + 1) f, h, e N f]; grind
theorem geometric (z : K) : ∀ N, (z - 1) * sum N (fun k => z ^ (k : Nat)) = z ^ N - 1
  | 0 => by simp only [sum]; rw [Semiring.pow_zero]; grind
  | N + 1 => by
    rw [sum_last N fun k => z ^ k, Semiring.pow_succ]
    have := geometric z N
    grind

/-- What N turned swaps add up to between states x and y: the part that moves q does not grow with N, since (z - 1) times it is (z^N - 1)
times the entry of one swap, with z the phase of one step between the two. -/
theorem turned_sum (w w' : K) (q : Fin n → Nat) (P : Fin n → Fin n → K) (N : Nat) (x y : Fin n) :
    (w ^ q x * w' ^ q y - 1) * sum N (fun k => turned w w' q P k x y) = ((w ^ q x * w' ^ q y) ^ N - 1) * P x y := by
  rw [← geometric, sum_congr (g := fun k : Fin N => P x y * (w ^ q x * w' ^ q y) ^ (k : Nat)), sum_mul]
  · grind
  · intro k; rw [turned, pow_mul, pow_mul, mul_pow]; grind

/-- THEOREM "Conservation" (i): where nothing records how far a swap is turned, the N turned swaps of the whole circle add, and their sum
keeps q: between states of unlike q nothing is left, and between states of like q all N count. -/
theorem unrecorded_turn (dom : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0) (w w' : K) (hw : w * w' = 1) (N : Nat) (full : w ^ N = 1)
    (q : Fin n → Nat) (apart : ∀ x y, q x ≠ q y → w ^ q x ≠ w ^ q y) (P : Fin n → Fin n → K) (x y : Fin n) :
    sum N (fun k => turned w w' q P k x y) = if q x = q y then num N * P x y else 0 := by
  have inv : ∀ m : Nat, w ^ m * w' ^ m = 1 := fun m => by rw [← mul_pow, hw, one_pow]
  by_cases h : q x = q y
  · rw [ite_eq_left h, ← sum_const]; refine sum_congr fun k => ?_
    rw [turned, ← h]; have := inv (k * q x); grind
  · rw [ite_eq_right h]
    have s := turned_sum w w' q P N x y
    have full' : w' ^ N = 1 := by have := inv N; rw [full] at this; grind
    have o : (w ^ q x * w' ^ q y) ^ N = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm N, Nat.mul_comm N, pow_mul, pow_mul, full, full', one_pow, one_pow]; grind
    rw [o] at s
    rcases dom _ _ (s.trans (by grind)) with z | z
    · refine absurd ?_ (apart x y h)
      have := inv (q y); grind
    · exact z
end

section
variable {A K : Type} [CommRing A] [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] (O : Records.Operators A K)

omit [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem star_pow (a : A) : ∀ k : Nat, O.star (a ^ k) = O.star a ^ k
  | 0 => by rw [Semiring.pow_zero, Semiring.pow_zero, O.star_one]
  | k + 1 => by rw [Semiring.pow_succ, O.star_mul, star_pow a k, Semiring.pow_succ]; grind
/-- THEOREM "Conservation" (i), its second sentence: let a record leave N turns of the swap open, each by one step of the phase w. Between
states whose q differ by c, one step brings the phase z = w^c, and the size of the sum of the N, times |z - 1|, is twice that of one swap
at most, however large N is. Between states of like q the sum grows as N. So the part that moves q by c falls as 1 / (N |z - 1|) against
the rest, and q is kept to about one over the range of the turn. (The squares of the sizes are compared.) -/
theorem recorded_range {n : Nat} (w : A) (hw : O.star w * w = 1) (q : Fin n → Nat) (P : Fin n → Fin n → A) (N : Nat) (x y : Fin n) :
    let S := (w ^ q x * O.star w ^ q y - 1) * sum N (fun k => turned w (O.star w) q P k x y)
    O.tr (O.star S * S) ≤ 4 * O.tr (O.star (P x y) * P x y) := by
  intro S
  have one : ∀ k : Nat, O.star (w ^ k) * w ^ k = 1 := fun k => by rw [star_pow, ← mul_pow, hw, one_pow]
  have hz : O.star (w ^ q x * O.star w ^ q y) * (w ^ q x * O.star w ^ q y) = 1 := by
    have a := one (q x); have b := one (q y)
    rw [star_pow] at a b
    rw [O.star_mul, star_pow, star_pow, O.star_star]; grind
  have hu : O.star ((w ^ q x * O.star w ^ q y) ^ N) * (w ^ q x * O.star w ^ q y) ^ N = 1 := by rw [star_pow, ← mul_pow, hz, one_pow]
  have e : S = ((w ^ q x * O.star w ^ q y) ^ N - 1) * P x y := turned_sum w (O.star w) q P N x y
  rw [e]
  generalize (w ^ q x * O.star w ^ q y) ^ N = u at hu
  -- the sizes of (u - 1) P and (u + 1) P add up to four times that of P
  have p := O.pos ((u + 1) * P x y)
  have t : O.tr (O.star ((u - 1) * P x y) * ((u - 1) * P x y)) + O.tr (O.star ((u + 1) * P x y) * ((u + 1) * P x y))
      = 4 * O.tr (O.star (P x y) * P x y) := by
    rw [← O.tr_add, ← O.tr_real]; congr 1
    rw [show (4 : K) = 1 + 1 + 1 + 1 by grind]
    simp only [O.star_mul, O.star_add, O.star_sub, O.star_one, O.real_add, O.real_one]
    generalize O.star u = v at *; generalize O.star (P x y) = r
    grind
  grind
end

/-! ## A change behind a surface (Theorem "Conservation", (ii)) -/

section
variable {K : Type} [CommRing K] {a b : Nat}

/-- The turn of all that lies behind a surface together with that of the links which cross it is one number c on the state: what is inside
has the charge q, the links the charge l, and only q + l = c occurs. -/
def OneNumber (q : Fin a → Int) (l : Fin b → Int) (c : Int) (s : Fin a → Fin b → K) : Prop := ∀ x y, q x + l y ≠ c → s x y = 0
/-- A change behind the surface leaves the links alone. -/
def inside (X : Fin a → Fin a → K) (s : Fin a → Fin b → K) : Fin a → Fin b → K := fun x y => sum a fun x' => X x x' * s x' y

/-- THEOREM "Conservation" (ii): a change behind a surface, whether it is a swap or not, leaves the turn unrecorded exactly if it alters q
nowhere (for each charge that can stand behind the surface). -/
theorem behind_a_surface (q : Fin a → Int) (l : Fin b → Int) (c : Int) (X : Fin a → Fin a → K) :
    (∀ s : Fin a → Fin b → K, OneNumber q l c s → OneNumber q l c (inside X s))
      ↔ ∀ x' x, (∃ y, q x + l y = c) → q x' ≠ q x → X x' x = 0 := by
  constructor
  · rintro h x' x ⟨y, hy⟩ ne
    have z := h (fun u v => if u = x ∧ v = y then 1 else 0) (fun u v huv => by
      have : ¬(u = x ∧ v = y) := fun e => huv (by rw [e.1, e.2]; exact hy)
      simp [this]) x' y (by omega)
    unfold inside at z
    rw [sum_one a x _ (fun i hi => by simp [hi]; grind)] at z
    simp at z; grind
  · intro h s hs x y hxy
    unfold inside
    refine (sum_congr fun x' => ?_).trans (sum_zero a)
    by_cases e : q x' + l y = c
    · rw [h x x' ⟨y, e⟩ (by omega)]; grind
    · rw [hs x' y e]; grind
end

/-! ## What a slow mode meets of a network (Lemma "Coupling at the ends") -/

/-- A network of S sites and L links: the link i leads from the site (net i).1 to the site (net i).2. -/
abbrev Net (S L : Nat) := Fin L → Fin S × Fin S
/-- A way along the links of a network, each taken forward or back. -/
inductive Way {S L : Nat} (net : Net S L) : Fin S → Fin S → Type
  | stay (a : Fin S) : Way net a a
  | on (i : Fin L) {b : Fin S} (w : Way net (net i).2 b) : Way net (net i).1 b
  | back (i : Fin L) {b : Fin S} (w : Way net (net i).1 b) : Way net (net i).2 b

section
variable {K : Type} [CommRing K] {S L : Nat} (net : Net S L)

/-- The phase that a way picks up from the links. -/
def phase (f : Fin L → K) : {a b : Fin S} → Way net a b → K
  | _, _, .stay _ => 0
  | _, _, .on i w => f i + phase f w
  | _, _, .back i w => - f i + phase f w
def join {a b c : Fin S} : Way net a b → Way net b c → Way net a c
  | .stay _, v => v
  | .on i w, v => .on i (join w v)
  | .back i w, v => .back i (join w v)
def turnBack {a b : Fin S} : Way net a b → Way net b a
  | .stay a => .stay a
  | .on i w => join net (turnBack w) (.back i (.stay _))
  | .back i w => join net (turnBack w) (.on i (.stay _))
theorem phase_join (f : Fin L → K) {a b c : Fin S} (w : Way net a b) (v : Way net b c) :
    phase net f (join net w v) = phase net f w + phase net f v := by
  induction w with
  | stay => simp only [join, phase]; grind
  | on i w ih => simp only [join, phase]; rw [ih]; grind
  | back i w ih => simp only [join, phase]; rw [ih]; grind
theorem phase_turnBack (f : Fin L → K) {a b : Fin S} (w : Way net a b) : phase net f (turnBack net w) = - phase net f w := by
  induction w with
  | stay => simp only [turnBack, phase]; grind
  | on i w ih => simp only [turnBack, phase]; rw [phase_join, ih]; simp only [phase]; grind
  | back i w ih => simp only [turnBack, phase]; rw [phase_join, ih]; simp only [phase]; grind

/-- LEMMA "Coupling at the ends", its first step: on a connected network, two modes whose phases agree round every closed way differ by a
change of basis at the sites, and only such modes do. The phases of the links act through the closed ways alone. -/
theorem only_closed_ways (conn : ∀ a b, Nonempty (Way net a b)) (f g : Fin L → K) :
    (∀ a (w : Way net a a), phase net f w = phase net g w) ↔ ∃ r : Fin S → K, ∀ i, f i = g i + (r (net i).2 - r (net i).1) := by
  constructor
  · intro h
    by_cases s : Nonempty (Fin S)
    · obtain ⟨o⟩ := s
      refine ⟨fun a => phase net f (Classical.choice (conn o a)) - phase net g (Classical.choice (conn o a)), fun i => ?_⟩
      have e := h o (join net (Classical.choice (conn o (net i).1)) (.on i (turnBack net (Classical.choice (conn o (net i).2)))))
      simp only [phase_join, phase, phase_turnBack] at e
      grind
    · exact ⟨fun _ => 0, fun i => absurd ⟨(net i).1⟩ s⟩
  · rintro ⟨r, h⟩
    have open' : ∀ a b (w : Way net a b), phase net f w = phase net g w + (r b - r a) := fun a b w => by
      induction w with
      | stay => simp only [phase]; grind
      | on i w ih => simp only [phase]; rw [ih, h i]; grind
      | back i w ih => simp only [phase]; rw [ih, h i]; grind
    intro a w; rw [open' a a w]; grind

/-- What the links bring to a site less what they take from it. -/
def gain (j : Fin L → K) (s : Fin S) : K :=
  sum L fun i => (if (net i).2 = s then j i else 0) - (if (net i).1 = s then j i else 0)
theorem pick (r : Fin S → K) (x : K) (a : Fin S) : sum S (fun s => r s * (if a = s then x else 0)) = r a * x := by
  rw [sum_one S a _ (fun s hs => by have : a ≠ s := fun e => hs e.symm
                                    simp [this]; grind)]
  simp

/-- LEMMA "Coupling at the ends": let the links carry j, and let every site off the free slots hand on what it is given. Then a mode that
is a change of basis, r at the site s, couples through the links held at the free slots alone, by what these take out. -/
theorem at_the_free_slots (j : Fin L → K) (r out : Fin S → K) (slot : Fin S → Bool) (kept : ∀ s, slot s = false → gain net j s = 0)
    (free : ∀ s, slot s = true → gain net j s = out s) :
    sum L (fun i => j i * (r (net i).2 - r (net i).1)) = sum S fun s => if slot s then r s * out s else 0 := by
  have e : ∀ i, j i * (r (net i).2 - r (net i).1)
      = sum S fun s => r s * ((if (net i).2 = s then j i else 0) - (if (net i).1 = s then j i else 0)) := fun i => by
    have h : ∀ s, r s * ((if (net i).2 = s then j i else 0) - (if (net i).1 = s then j i else 0))
        = r s * (if (net i).2 = s then j i else 0) + -1 * (r s * (if (net i).1 = s then j i else 0)) := fun s => by grind
    rw [sum_congr h, sum_add, sum_mul, pick, pick]; grind
  rw [sum_congr e, sum_comm]
  refine sum_congr fun s => ?_
  rw [sum_mul]; change r s * gain net j s = _
  cases h : slot s with
  | false => rw [kept s h]; simp; grind
  | true => rw [free s h]; simp
/-- The changes of basis that move no phase of a link are one phase for the whole network, so on S sites they fill S - 1 dimensions. -/
theorem only_uniform (conn : ∀ a b, Nonempty (Way net a b)) (r : Fin S → K) :
    (∀ i, r (net i).2 - r (net i).1 = 0) ↔ ∀ a b, r a = r b := by
  constructor
  · intro h a b
    have along : ∀ a b (_ : Way net a b), r a = r b := fun a b w => by
      induction w with
      | stay => rfl
      | on i w ih => rw [← ih]; have := h i; grind
      | back i w ih => rw [← ih]; have := h i; grind
    exact along a b (Classical.choice (conn a b))
  · intro h i; rw [h (net i).2 (net i).1]; grind
end

section
variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

theorem sum_le : ∀ (n : Nat) (f g : Fin n → K), (∀ i, f i ≤ g i) → sum n f ≤ sum n g
  | 0, _, _, _ => by simp only [sum]; grind
  | n + 1, f, g, h => by
    have a := h 0; have b := sum_le n (fun i => f i.succ) (fun i => g i.succ) fun i => h i.succ
    simp only [sum]; grind
/-- LEMMA "Coupling at the ends", at order one: let the link at the free slot s carry the charge q s, of a size up to c s, and let the
mode differ there from its value r0 at the body by d s, which is kr at most. Then it couples through the total charge, r0 (q 1 + ... + q
S), up to kr times the sizes together. -/
theorem total_charge (S : Nat) (r0 kr : K) (d q c : Fin S → K) (near : ∀ s, -kr ≤ d s ∧ d s ≤ kr) (size : ∀ s, -c s ≤ q s ∧ q s ≤ c s) :
    -(kr * sum S c) ≤ sum S (fun s => (r0 + d s) * q s) - r0 * sum S q ∧
      sum S (fun s => (r0 + d s) * q s) - r0 * sum S q ≤ kr * sum S c := by
  have e : sum S (fun s => (r0 + d s) * q s) - r0 * sum S q = sum S fun s => d s * q s := by
    rw [sum_congr (g := fun s => r0 * q s + d s * q s) (fun s => by grind), sum_add, sum_mul]; grind
  have term : ∀ s, d s * q s ≤ kr * c s ∧ -kr * c s ≤ d s * q s := fun s => by
    have ⟨a, b⟩ := near s
    have ⟨a', b'⟩ := size s
    have p1 := OrderedRing.mul_nonneg (show 0 ≤ kr - d s by grind) (show 0 ≤ c s + q s by grind)
    have p2 := OrderedRing.mul_nonneg (show 0 ≤ kr + d s by grind) (show 0 ≤ c s - q s by grind)
    have p3 := OrderedRing.mul_nonneg (show 0 ≤ kr - d s by grind) (show 0 ≤ c s - q s by grind)
    have p4 := OrderedRing.mul_nonneg (show 0 ≤ kr + d s by grind) (show 0 ≤ c s + q s by grind)
    constructor <;> grind
  rw [e]
  have u := sum_le S _ _ fun s => (term s).1
  have l := sum_le S _ _ fun s => (term s).2
  rw [sum_mul] at u l
  constructor <;> grind
end

/-! ## The ticks and the mass (Lemma "Coupling of the ticks", Proposition "Equivalence") -/

section
variable {K : Type} [CommRing K] {S L : Nat}

/-- LEMMA "Coupling of the ticks": a mode of the ticks that moves the site s by m s, in four directions, meets a network through the links
held at its free slots. Let these take out the momentum p s at the place x s. A shift m0 of all sites alike couples through the total
momentum, and a small Lorentz turn w about the origin, which is odd, through the angular momentum, the sum of p x - x p. -/
theorem ticks (net : Net S L) (j : Fin 4 → Fin L → K) (x p : Fin 4 → Fin S → K) (slot : Fin S → Bool)
    (kept : ∀ a s, slot s = false → gain net (j a) s = 0 ∧ p a s = 0) (free : ∀ a s, slot s = true → gain net (j a) s = p a s)
    (m0 : Fin 4 → K) (w : Fin 4 → Fin 4 → K) (odd : ∀ a b, w a b = - w b a) :
    let m := fun a s => m0 a + sum 4 fun b => w a b * x b s
    2 * sum 4 (fun a => sum L fun i => j a i * (m a (net i).2 - m a (net i).1))
      = 2 * sum 4 (fun a => m0 a * sum S (p a)) + sum 4 fun a => sum 4 fun b => w a b * sum S fun s => p a s * x b s - p b s * x a s := by
  intro m
  have h : ∀ a, sum L (fun i => j a i * (m a (net i).2 - m a (net i).1)) = sum S fun s => m a s * p a s := fun a => by
    rw [at_the_free_slots net (j a) (m a) (p a) slot (fun s hs => (kept a s hs).1) (free a)]
    refine sum_congr fun s => ?_
    cases hs : slot s with
    | false => rw [(kept a s hs).2]; simp; grind
    | true => simp
  have split : ∀ a, sum S (fun s => m a s * p a s) = m0 a * sum S (p a) + sum 4 fun b => w a b * sum S fun s => p a s * x b s := fun a => by
    have e : ∀ s, m a s * p a s = m0 a * p a s + sum 4 fun b => w a b * (p a s * x b s) := fun s => by
      have : sum 4 (fun b => w a b * (p a s * x b s)) = p a s * sum 4 fun b => w a b * x b s := by
        rw [← sum_mul]; exact sum_congr fun b => by grind
      rw [this]; grind
    rw [sum_congr e, sum_add, sum_mul, sum_comm]; congr 1; exact sum_congr fun b => sum_mul S _ _
  rw [sum_congr fun a => (h a).trans (split a), sum_add]
  have t : sum 4 (fun a => sum 4 fun b => w a b * sum S fun s => p a s * x b s - p b s * x a s)
      = 2 * sum 4 fun a => sum 4 fun b => w a b * sum S fun s => p a s * x b s := by
    have d : ∀ a b, w a b * sum S (fun s => p a s * x b s - p b s * x a s)
        = w a b * sum S (fun s => p a s * x b s) + w b a * sum S fun s => p b s * x a s := fun a b => by
      rw [sum_congr (g := fun s => p a s * x b s + -1 * (p b s * x a s)) (fun s => by grind), sum_add, sum_mul, odd b a]; grind
    rw [sum_congr fun a => (sum_congr (d a)).trans (sum_add 4 _ _), sum_add, sum_comm 4 4 fun a b => w b a * _]; grind
  rw [t]; grind
end

section
variable {K : Type} [Field K]

theorem three {K : Type} [CommRing K] (f : Fin 3 → K) : sum 3 f = f 0 + f 1 + f 2 := by
  show f 0 + (f 1 + (f 2 + 0)) = f 0 + f 1 + f 2
  generalize f 0 = x; generalize f 1 = y; generalize f 2 = z; grind
def dot (u v : Fin 3 → K) : K := sum 3 fun a => u a * v a
/-- The energy and the momentum of a part, e and p at rest, once the body moves on with the velocity v; g is the Lorentz factor. -/
def movedEnergy (g : K) (v : Fin 3 → K) (e : K) (p : Fin 3 → K) : K := g * (e + dot v p)
def movedMomentum (g : K) (v : Fin 3 → K) (e : K) (p : Fin 3 → K) : Fin 3 → K := fun a =>
  p a + g * g / (1 + g) * dot v p * v a + g * v a * e
/-- This is a Lorentz transformation: it keeps e^2 - p^2. -/
theorem moved_keeps (g : K) (v : Fin 3 → K) (e : K) (p : Fin 3 → K) (hg : g * g * (1 - dot v v) = 1) (h1 : 1 + g ≠ 0) :
    movedEnergy g v e p * movedEnergy g v e p - dot (movedMomentum g v e p) (movedMomentum g v e p) = e * e - dot p p := by
  have k : g * g / (1 + g) * (1 + g) = g * g := by grind
  unfold movedEnergy movedMomentum dot at *
  simp only [three] at *
  generalize g * g / (1 + g) = h at *
  generalize v 0 = v0 at *; generalize v 1 = v1 at *; generalize v 2 = v2 at *
  generalize p 0 = p0; generalize p 1 = p1; generalize p 2 = p2
  -- h^2 v^2 + 2 h = g^2, after a product with (1 + g)^2
  have s : h * h * (v0 * v0 + v1 * v1 + v2 * v2) + 2 * h = g * g := by
    have q : (1 + g) * (1 + g) * (h * h * (v0 * v0 + v1 * v1 + v2 * v2) + 2 * h - g * g) = 0 := by grind
    grind
  have t : g * g * (v0 * v0 + v1 * v1 + v2 * v2) = g * g - 1 := by grind
  have u : g * h * (v0 * v0 + v1 * v1 + v2 * v2) = g * g - g := by
    have q : (1 + g) * (g * h * (v0 * v0 + v1 * v1 + v2 * v2) - (g * g - g)) = 0 := by grind
    grind
  grind

/-- PROPOSITION "Equivalence": let a body have any number of parts, of any energies e and momenta p that add up to no momentum at rest. In
motion at v, its momentum is E0 g v, with E0 the sum of the energies, so E0 is its inertial mass, and by `ticks` the same sum is what a
mode of the ticks couples to at rest. Its charges, its composition, and its binding do not enter. -/
theorem one_mass (n : Nat) (e : Fin n → K) (p : Fin n → Fin 3 → K) (rest : ∀ a, sum n (fun i => p i a) = 0) (g : K) (v : Fin 3 → K) :
    (∀ a, sum n (fun i => movedMomentum g v (e i) (p i) a) = sum n e * (g * v a)) ∧
      sum n (fun i => movedEnergy g v (e i) (p i)) = sum n e * g := by
  have z : sum n (fun i => dot v (p i)) = 0 := by
    unfold dot
    rw [sum_comm n 3 fun i a => v a * p i a]
    exact (sum_congr fun a => by rw [sum_mul, rest a]; grind).trans (sum_zero 3)
  constructor
  · intro a
    have h : ∀ i, movedMomentum g v (e i) (p i) a = p i a + (g * g / (1 + g) * v a * dot v (p i) + g * v a * e i) := fun i => by
      unfold movedMomentum; grind
    rw [sum_congr h, sum_add, sum_add, sum_mul, sum_mul, rest a, z]; grind
  · have h : ∀ i, movedEnergy g v (e i) (p i) = g * e i + g * dot v (p i) := fun i => by unfold movedEnergy; grind
    rw [sum_congr h, sum_add, sum_mul, sum_mul, z]; grind
end

end Kept
end ChainTheory
