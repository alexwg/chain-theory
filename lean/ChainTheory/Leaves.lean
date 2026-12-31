import ChainTheory.Algebra

/- ChainTheory.Leaves: Part M, the charges at a body's leaves.
   Checks Sec. S13 (Generations, Lemmas "Leaves" and "The weak dock"). -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part M. Leaves: the charges at a body's leaves -/

/-!
What this part checks, on the charges at a body's leaves, its qudits of one link (the paper's Sec. XI, Particles; Lemmas "Leaves" and "The
weak dock"), each charge taken times 6 to stay in the integers, a ket end counted +1 and a bra end -1:
(M1) The four rows of the figure of the three networks. A body is its two measured docks' orientations, f_s at the singlet dock and f_w
at the weak dock, each taken at its free slot; its dark doublets' orientations a, each taken at its end on its own link; its strings'
  orientations s, each taken at its color qutrit's end; and whether its count's record leaves its unit outside the body. The charges are B =
  sum s/3, L = sum s - sum a, F = 3B + L, T3 = f_w/2, Y = sum a/2 - sum s/3, the count's charge q = (f_s + f_w)/2 - F, or none where the
  record leaves its unit, and Q = q + 2B. The charged lepton (f_s, f_w, a) = (+1, -1, -1), the neutral network (+1, +1, -1), the down-type
  quark (f_s, f_w, a, s) = (+1, -1, +1, +1), and the up-type quark (-1, +1, +1, +1), its record leaving its unit in the string, have (Q, T3,
  Y, B, L) = (-1, -1/2, -1/2, 0, 1), (0, 1/2, -1/2, 0, 1), (-1/3, -1/2, 1/6, 1/3, 0), and (2/3, 1/2, 1/6, 1/3, 0): the Standard Model's e,
  nu_e, d, u, each with Q = T3 + Y. With every orientation reversed, any body has the negatives of all five, those of its antiparticle.
(M2) T3's form. Of the 125 forms c_s f_s + c_w f_w + c_F F with each coefficient 0, +-1/2, or +-1, exactly one is a weight of the dark
  doublet, +-1/2, at every f_s, f_w, F = +-1, gives -F/2 where the docks pair as the down-type quark's, f_s = F and f_w = -F, and gives +F/2
  where both docks are of the orientation F: f_w/2.
(M3) Where Q's two forms agree. On a body with one dark doublet and one string, at every orientation of its docks, dark doublet, and string
  and either fate of its record's unit, q + 2B = T3 + Y exactly when the dark doublet and the string are of one orientation (F = +-1, not
  +-3) and the dock the record's fate names is of the orientation F: the singlet dock where the record keeps its unit, the weak dock where
  it leaves it. On a body with one dark doublet and no string, at every orientation, exactly when the singlet dock is of the orientation F.
(M4) Quantization. On a body with one dark doublet and a weak dock, whatever its strings and their number,
  6(T3 + Y) + 2t is a multiple of 6, t the net orientation of its strings: Q = -t/3 modulo one.
What rests on the paper: the charges, with T3 = f_w/2 and Y = (B - L)/2 (Lemma "Leaves"); the orientations of each network's leaves (Lemmas
"Leaves" and "The weak dock"); which of its orientations is the down-type quark, which the up-type, and where the record leaves its unit
(Lemma "The weak dock", Proposition "Quark charges"). What rests on the Standard Model: its quantum numbers, which appear only in theorem
statements.
This part's main theorem depends on no other part.
-/

namespace Leaves

/-- A body at its leaves: its measured docks' orientations at their free slots (the singlet dock's `fs`, the weak dock's `fw`), its dark
doublets' at their ends on their own links, its strings' at their color qutrits' ends, and whether its count's record leaves its unit
outside the body. -/
structure Body where
  fs : Int
  fw : Int
  a : List Int
  s : List Int
  leaves : Bool
deriving DecidableEq, Repr

def total : List Int → Int
  | [] => 0
  | x :: xs => x + total xs

/-! ## M0. The charges, times 6 -/

def F (b : Body) : Int := 2 * total b.s - total b.a
def sixB (b : Body) : Int := 2 * total b.s
def sixL (b : Body) : Int := 6 * (total b.s - total b.a)
def sixT3 (b : Body) : Int := 3 * b.fw
def sixY (b : Body) : Int := 3 * total b.a - 2 * total b.s
/-- The count's charge: (f_s + f_w)/2 - F, or none where the record leaves its unit outside the body. -/
def sixq (b : Body) : Int := if b.leaves then 0 else 3 * (b.fs + b.fw) - 6 * F b
def sixQ (b : Body) : Int := sixq b + 2 * sixB b
/-- (Q, T3, Y, B, L), times 6. -/
def charges (b : Body) : List Int := [sixQ b, sixT3 b, sixY b, sixB b, sixL b]

/-! ## M1. The four rows and their antiparticles -/

def lepton : Body := ⟨1, -1, [-1], [], false⟩
def neutral : Body := ⟨1, 1, [-1], [], false⟩
def down : Body := ⟨1, -1, [1], [1], false⟩
def up : Body := ⟨-1, 1, [1], [1], true⟩
/-- The antiparticle: every orientation reversed. -/
def anti (b : Body) : Body := ⟨-b.fs, -b.fw, b.a.map (fun x => -x), b.s.map (fun x => -x), b.leaves⟩

theorem rows :
    charges lepton = [-6, -3, -3, 0, 6] ∧ charges neutral = [0, 3, -3, 0, 6] ∧
    charges down = [-2, -3, 1, 2, 0] ∧ charges up = [4, 3, 1, 2, 0] := by decide +kernel

theorem q_is_t3_plus_y :
    [lepton, neutral, down, up].all (fun b => sixQ b == sixT3 b + sixY b) = true := by decide +kernel

theorem antiparticle (b : Body) : charges (anti b) = (charges b).map (fun x => -x) := by
  have total_neg : ∀ xs : List Int, total (xs.map (fun x => -x)) = - total xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map, total, ih]; omega
  obtain ⟨fs, fw, a, s, l⟩ := b
  simp only [charges, anti, sixQ, sixq, sixT3, sixY, sixB, sixL, F, total_neg, List.map, List.cons.injEq, and_true]
  cases l
  · simp only [Bool.false_eq_true, ite_false]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · simp only [ite_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The rows' docks against F, as Lemma "The weak dock" and Proposition "Quark charges" name them: the charged lepton and the down-type
quark with the singlet dock of the orientation F and the weak dock of the orientation -F, the neutral network with both of the orientation
F, the up-type quark the reverse of the down-type quark at each dock, its record leaving its unit. -/
theorem dock_patterns :
    [lepton, neutral, down, up].map (fun b => (b.fs * F b, b.fw * F b, b.leaves)) =
      [(1, -1, false), (1, 1, false), (1, -1, false), (-1, 1, true)] := by decide +kernel

/-! ## M2. T3's form -/

def pm : List Int := [-1, 1]
/-- Twice a linear form c_s f_s + c_w f_w + c_F F, its coefficients doubled. -/
def twoT3 (c : Int × Int × Int) (fs fw f : Int) : Int := c.1 * fs + c.2.1 * fw + c.2.2 * f
def isWeight (c : Int × Int × Int) : Bool :=
  pm.all fun fs => pm.all fun fw => pm.all fun f => twoT3 c fs fw f == 1 || twoT3 c fs fw f == -1
def downAndFlip (c : Int × Int × Int) : Bool :=
  pm.all fun f => twoT3 c f (-f) f == -f && twoT3 c f f f == f
/-- The 125 doubled coefficient triples, each coefficient 0, +-1, or +-2. -/
def triples : List (Int × Int × Int) :=
  [-2, -1, 0, 1, 2].flatMap fun x => [-2, -1, 0, 1, 2].flatMap fun y => [-2, -1, 0, 1, 2].map fun z => (x, y, z)

theorem t3_form : triples.length = 125 ∧ triples.filter (fun c => isWeight c && downAndFlip c) = [(0, 1, 0)] := by
  decide +kernel

/-! ## M3. Where Q's two forms agree -/

def agree (b : Body) : Bool := sixQ b == sixT3 b + sixY b

theorem agreement_one_string :
    (pm.all fun fs => pm.all fun fw => pm.all fun a => pm.all fun s => [false, true].all fun l =>
      let b : Body := ⟨fs, fw, [a], [s], l⟩
      agree b == (a == s && (if l then fw == F b else fs == F b))) = true := by decide +kernel

theorem agreement_no_string :
    (pm.all fun fs => pm.all fun fw => pm.all fun a =>
      let b : Body := ⟨fs, fw, [a], [], false⟩
      agree b == (fs == F b)) = true := by decide +kernel

/-! ## M4. Quantization -/

theorem quantization (fs fw a : Int) (s : List Int) (l : Bool) (hw : fw = 1 ∨ fw = -1) (ha : a = 1 ∨ a = -1) :
    (sixT3 ⟨fs, fw, [a], s, l⟩ + sixY ⟨fs, fw, [a], s, l⟩ + 2 * total s) % 6 = 0 := by
  simp only [sixT3, sixY, total]; omega

/-- MAIN THEOREM. With the definitions above and no hypothesis: the four rows give the Standard Model's charges, each with Q = T3 + Y, and
every antiparticle the negatives; each row's docks against F, the up-type quark's the reverse of the down-type quark's; T3 = f_w/2 is the
one form of its kind; Q's two forms agree where Lemma "The weak dock" says; and Q = -t/3 modulo one. -/
theorem main :
    (charges lepton = [-6, -3, -3, 0, 6] ∧ charges neutral = [0, 3, -3, 0, 6] ∧
      charges down = [-2, -3, 1, 2, 0] ∧ charges up = [4, 3, 1, 2, 0]) ∧
    [lepton, neutral, down, up].all (fun b => sixQ b == sixT3 b + sixY b) = true ∧
    (∀ b : Body, charges (anti b) = (charges b).map (fun x => -x)) ∧
    [lepton, neutral, down, up].map (fun b => (b.fs * F b, b.fw * F b, b.leaves)) =
      [(1, -1, false), (1, 1, false), (1, -1, false), (-1, 1, true)] ∧
    (triples.length = 125 ∧ triples.filter (fun c => isWeight c && downAndFlip c) = [(0, 1, 0)]) ∧
    (pm.all fun fs => pm.all fun fw => pm.all fun a => pm.all fun s => [false, true].all fun l =>
      let b : Body := ⟨fs, fw, [a], [s], l⟩
      agree b == (a == s && (if l then fw == F b else fs == F b))) = true ∧
    (pm.all fun fs => pm.all fun fw => pm.all fun a =>
      let b : Body := ⟨fs, fw, [a], [], false⟩
      agree b == (fs == F b)) = true ∧
    (∀ (fs fw a : Int) (s : List Int) (l : Bool), (fw = 1 ∨ fw = -1) → (a = 1 ∨ a = -1) →
      (sixT3 ⟨fs, fw, [a], s, l⟩ + sixY ⟨fs, fw, [a], s, l⟩ + 2 * total s) % 6 = 0) :=
  ⟨rows, q_is_t3_plus_y, antiparticle, dock_patterns, t3_form, agreement_one_string, agreement_no_string,
    quantization⟩

end Leaves

end ChainTheory
