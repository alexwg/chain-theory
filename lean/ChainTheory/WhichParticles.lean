/- ChainTheory.WhichParticles: Part S, which networks are particles: the counts behind it, at every size.
   Checks the arithmetic of "Which particles exist" in Sec. S13 (Generations). -/

set_option autoImplicit false

namespace ChainTheory
namespace WhichParticles

/-!
A network is given by the numbers of levels of its qudits. What a qudit adds to the loops is half of its levels less two. That a body
stays in one piece when it is measured, that a ring of links of rank three names the weak dock, and that nothing calls for further loops are the
paper's.
-/

/-- The levels less two, added up. -/
def extra : List Nat → Nat
  | [] => 0
  | d :: ds => (d - 2) + extra ds

/-- How many of the qudits are qutrits. -/
def qutrits : List Nat → Nat
  | [] => 0
  | d :: ds => (if d = 3 then 1 else 0) + qutrits ds

/-- Loops from slots: n qudits with 2 n + 2 h + e slots in all, h of them hubs of four levels, f slots open, the others on links. If at
most 1 + h loops are independent, the other qudits add f at most, and if they add just f, then 1 + h are. -/
theorem loops_from_slots (n h e f links loops : Nat) (slots : 2 * links + f = 2 * n + 2 * h + e) (l : links + 1 = n + loops) :
    (loops ≤ 1 + h → e ≤ f) ∧ (e = f → loops = 1 + h) := by omega

/-- Dimension four in bodies: of the qudits off the core, let those that count as hubs stand in `hubs` and all others in `rest`. If the
loops are the core's and one for each hub, so that twice the hubs and one for the string (s = 1) or none (s = 0) is all that they add,
then every hub has four levels, and what the others add is the string's one. -/
theorem hubs_have_four (hubs rest : List Nat) (s : Nat) (h : ∀ d ∈ hubs, 4 ≤ d)
    (sum : extra hubs + extra rest = 2 * hubs.length + s) (q : s ≤ extra rest) :
    (∀ d ∈ hubs, d = 4) ∧ extra rest = s := by
  have low : ∀ l : List Nat, (∀ d ∈ l, 4 ≤ d) → 2 * l.length ≤ extra l := by
    intro l
    induction l with
    | nil => intro _; simp [extra]
    | cons d ds ih =>
      intro hl
      have h1 := hl d (by simp)
      have h2 := ih (fun e he => hl e (by simp [he]))
      simp only [extra, List.length_cons]; omega
  have hl := low hubs h
  have hr : extra rest = s := by omega
  have he : extra hubs = 2 * hubs.length := by omega
  refine ⟨?_, hr⟩
  clear sum q hl hr
  induction hubs with
  | nil => intro d hd; simp at hd
  | cons d ds ih =>
    have h1 := h d (by simp)
    have h2 := low ds (fun e hh => h e (by simp [hh]))
    simp only [extra, List.length_cons] at he
    intro e hm
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · exact ih (fun e hh => h e (by simp [hh])) (by omega) e hm

/-- Two open ends: the loops are half of what the qudits add. -/
theorem loops_two_docks (n e links loops : Nat) (slots : 2 * links + 2 = 2 * n + e) (l : links + 1 = n + loops) :
    2 * loops = e := by omega

/-- Bodies with a dark doublet: let the qudits that are no hubs add as many as there are open ends, at most. If as many of them as there
are open ends have three levels or more, the corners of the ring and the string's qudit, then these are qutrits and all others qubits. -/
theorem corners_are_qutrits (corners rest : List Nat) (large : ∀ d ∈ corners, 3 ≤ d) (two : ∀ d ∈ rest, 2 ≤ d)
    (adds : extra corners + extra rest ≤ corners.length) : (∀ d ∈ corners, d = 3) ∧ ∀ d ∈ rest, d = 2 := by
  have low : ∀ l : List Nat, (∀ d ∈ l, 3 ≤ d) → l.length ≤ extra l ∧ (extra l ≤ l.length → ∀ d ∈ l, d = 3) := by
    intro l
    induction l with
    | nil => intro _; simp [extra]
    | cons d ds ih =>
      intro h
      have h1 := h d (by simp)
      have ⟨a, b⟩ := ih (fun e he => h e (by simp [he]))
      simp only [extra, List.length_cons]
      refine ⟨by omega, fun t x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact b (by omega) x hx
  have none : ∀ l : List Nat, (∀ d ∈ l, 2 ≤ d) → extra l = 0 → ∀ d ∈ l, d = 2 := by
    intro l
    induction l with
    | nil => intro _ _ d hd; simp at hd
    | cons d ds ih =>
      intro h t x hx
      have h1 := h d (by simp)
      simp only [extra] at t
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact ih (fun e he => h e (by simp [he])) (by omega) x hx
  have ⟨a, b⟩ := low corners large
  exact ⟨b (by omega), none rest two (by omega)⟩

/-- The ways: 27 on the core, or 45 with a string, and 40 for each hub, at one measurement and with the open labels. -/
theorem ways_of_bodies : (27 + 40 = 67 ∧ 3 ^ 2 * (27 + 80) = 963 ∧ 3 ^ 3 * (27 + 120) = 3969) ∧
    (45 + 40 = 85 ∧ 3 ^ 2 * (45 + 80) = 1125 ∧ 3 ^ 3 * (45 + 120) = 4455) := by decide

/-- Qubits and qutrits with two open ends: the number of qutrits is even. -/
theorem even_qutrits (l : List Nat) (small : ∀ d ∈ l, d = 2 ∨ d = 3) (links : Nat) (slots : 2 * links + 2 = l.foldr (· + ·) 0) :
    qutrits l % 2 = 0 := by
  have key : ∀ l : List Nat, (∀ d ∈ l, d = 2 ∨ d = 3) → (l.foldr (· + ·) 0) % 2 = qutrits l % 2 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons d ds ih =>
      intro h
      have h1 := h d (by simp)
      have h2 := ih (fun e he => h e (by simp [he]))
      simp only [List.foldr_cons, qutrits]
      rcases h1 with e | e <;> simp [e] <;> omega
  have := key l small
  omega

/-- Four qutrits or more, all slots but two on t links of nine ways and s of six: 45 ways or more. -/
theorem forty_five (q t s b : Nat) (four : 4 ≤ q) (docks : b ≤ 2) (slots : 2 * t + s + b = 3 * q) : 45 ≤ 9 * t + 6 * s := by omega

/-- A ququart: four links of eight ways or more, and one more of four: 36 ways, and just 36 only if each has its least. -/
theorem thirty_six (a b c d e : Nat) (ha : 8 ≤ a) (hb : 8 ≤ b) (hc : 8 ≤ c) (hd : 8 ≤ d) (he : 4 ≤ e) :
    36 ≤ a + b + c + d + e ∧ (a + b + c + d + e = 36 → a = 8 ∧ b = 8 ∧ c = 8 ∧ d = 8 ∧ e = 4) := by omega

/-- The product by which epsilon_3 joins two directions of a qutrit to the third. -/
def cross (x y : Int × Int × Int) : Int × Int × Int :=
  (x.2.1 * y.2.2 - x.2.2 * y.2.1, x.2.2 * y.1 - x.1 * y.2.2, x.1 * y.2.1 - x.2.1 * y.1)

def size2 (x : Int × Int × Int) : Int := x.1 * x.1 + x.2.1 * x.2.1 + x.2.2 * x.2.2

/-- One link of rank three: two links to qubits on the planes (l, u) and (l, v), with v at the angle whose cosine and sine are as c to s.
The weights of the first one's end, times c^2 + s^2, are c^2 + s^2 on l and s^2 more on u. -/
theorem weights (c s : Int) :
    (c * c + s * s) * size2 (cross (1, 0, 0) (1, 0, 0)) + size2 (cross (1, 0, 0) (0, c, s)) = c * c + s * s ∧
    (c * c + s * s) * size2 (cross (0, 1, 0) (1, 0, 0)) + size2 (cross (0, 1, 0) (0, c, s)) = (c * c + s * s) + s * s := by
  constructor <;> simp [cross, size2, Int.neg_mul_neg] <;> omega

/-- So this end is uniform only if the two planes are one, and then the third link has one direction alone. -/
theorem one_direction (c s : Int) (uniform : (c * c + s * s) + s * s = c * c + s * s) :
    s = 0 ∧ ∀ x ∈ [cross (1, 0, 0) (0, c, s), cross (0, 1, 0) (1, 0, 0), cross (0, 1, 0) (0, c, s)], x.1 = 0 ∧ x.2.1 = 0 := by
  have h : s * s = 0 := by omega
  have hs : s = 0 := by rcases Int.mul_eq_zero.mp h with h | h <;> exact h
  subst hs
  refine ⟨rfl, ?_⟩
  intro x hx
  simp [cross] at hx
  rcases hx with rfl | rfl | rfl <;> simp

/-- Six times the charge in its two forms, with f and g the orientations of the weak dock and the other one, three times B, and L: with
the unit in the body, they agree just where g is F = 3 B + L, and with the unit outside it, just where f is. -/
theorem forms_agree (f g B3 L : Int) :
    (3 * (f + g - 2 * (B3 + L)) + 4 * B3 = 3 * f + (B3 - 3 * L) ↔ g = B3 + L) ∧
    (4 * B3 = 3 * f + (B3 - 3 * L) ↔ f = B3 + L) := by omega

end WhichParticles
end ChainTheory
