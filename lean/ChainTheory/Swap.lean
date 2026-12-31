import ChainTheory.Algebra

/- ChainTheory.Swap: Part C, the swap: what it keeps and what it can change.
   Checks Sec. S3 (Events, Lemma "What swaps keep") and the rank and the condition at each site (`contact` in the names here) of Sec. S11 (Particles). -/

set_option autoImplicit false

namespace ChainTheory

/-! # Part C. The swap's conservation theorems -/

/-!
What this part checks, with the definitions of C1: that an admissible swap keeps every qudit's degree, the
number of links, the multiset of link ends and so the set of qudits that carry a link (T1, T2, T4); that a swap
none of whose four qudits is a ququart keeps the links at ququarts, hence the hubs (T5); that an admissible swap
keeps a network simple; the two examples of T3 (iii) and (iv), and that rank C never raises the product of the ranks
(T3 (ii)); that rank C is (F) "full pair" and (L) "no copy gains rank" (T11); that rank C implies (F) and the
total-only condition, and that on the 81 dimension tuples "(F) and total-only" agrees with rank C on 65 (the
total-only condition alone on 49); that under rank C no qudit's link rank rises (T8), so a rank bound at a qudit is
kept; that under rank C and the reach rule no swap lowers the number of dark links (T12); the core lemma (T6);
that under rank C and the reach rule no admissible swap consumes a link of a qutrit triangle when every link of
rank ≥ 3 has an end in the triangle (T9); and that a local swap keeps a set of qudits closed (no link to the
outside), has its four qudits all inside or all outside it, and keeps its free slots (T10).
What rests on the paper: the physical interpretation of the definitions (rank C, the reach rule and
locality are modelling choices of the paper), and the interpretive half of T10 ("never known").
-/

namespace Swap

/-! ## C1. The definitions -/

/-- The dimensions in scope: qubits, qutrits and ququarts. -/
def Dims : List Nat := [2, 3, 4]

/-- A link joins two qudits, named by their indices. `(x, y)` and `(y, x)` are the same link. -/
abbrev Link := Nat × Nat

/-- A network: a finite list of links. Each qudit's dimension is given apart, by a function `dim : Nat → Nat`,
which no swap changes. -/
abbrev Network := List Link

/-- The rank of a link between qudits of dimensions x and y. Every link is a full pair, of rank min(x, y). -/
def rk (x y : Nat) : Nat := min x y

/-- The measurement bound: a link of type (x, y) is measurable iff x y ≤ 6, and dark otherwise. -/
abbrev Measurable (x y : Nat) : Prop := x * y ≤ 6

/-- 1 for a dark link of type (x, y), 0 for a measurable one. -/
def dark (x y : Nat) : Nat := if x * y ≤ 6 then 0 else 1

/-- The link `l` joins `x` and `y`, in either order. -/
def joins (x y : Nat) (l : Link) : Bool := (l.1 == x && l.2 == y) || (l.1 == y && l.2 == x)

/-- The qudit `v` is an end of the link `l`. -/
def meets (v : Nat) (l : Link) : Bool := l.1 == v || l.2 == v

/-- The network has a link joining `x` and `y`. -/
def has (w : Network) (x y : Nat) : Bool := w.any (joins x y)

/-- The degree of a qudit: the number of links at it. -/
def degree (w : Network) (v : Nat) : Nat := w.countP (meets v)

/-- The link ends: each link contributes its two ends. -/
def ends (w : Network) : List Nat := w.flatMap (fun l => [l.1, l.2])

/-- A simple network: no link joins a qudit to itself, and no two links join the same two qudits. -/
def Simple (w : Network) : Prop := (∀ l ∈ w, l.1 ≠ l.2) ∧ w.Pairwise (fun l m => joins l.1 l.2 m = false)

/-- An admissible swap on the qudits a, b, c, d: they are distinct, (a, b) and (c, d) are links of the network, and
(b, c) and (a, d) are not. -/
structure Admissible (w : Network) (a b c d : Nat) : Prop where
  distinct : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
  has_ab : has w a b = true
  has_cd : has w c d = true
  no_bc : has w b c = false
  no_ad : has w a d = false

instance (w : Network) (a b c d : Nat) : Decidable (Admissible w a b c d) :=
  decidable_of_iff ((a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
      has w a b = true ∧ has w c d = true ∧ has w b c = false ∧ has w a d = false)
    ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

/-- THE SWAP: the links (a, b) and (c, d) are replaced by (b, c) and (a, d). The copies at b and c are
distilled; a and d are the far ends. One link joining a and b, and one joining c and d, are erased. -/
def swap (w : Network) (a b c d : Nat) : Network :=
  (b, c) :: (a, d) :: ((w.eraseP (joins a b)).eraseP (joins c d))

/-- RANK C, on the dimensions of a, b, c, d: both new links have rank r = min(rank ab, rank cd, rank bc). Each new link is a full pair, so
(b, c) has rank min(d_b, d_c) and (a, d) has rank min(d_a, d_d). -/
abbrev RankC (da db dc dd : Nat) : Prop :=
  rk db dc = min (min (rk da db) (rk dc dd)) (rk db dc) ∧
  rk da dd = min (min (rk da db) (rk dc dd)) (rk db dc)

/-- THE REACH RULE: if the distilled pair (b, c) is measurable, neither consumed link is dark. -/
abbrev Reach (da db dc dd : Nat) : Prop := Measurable db dc → Measurable da db ∧ Measurable dc dd

/-- Condition (i) of T3: the new (a, d), a full pair, has rank at most the channel's,
min(d_a, d_d) ≤ min(rank ab, rank bc, rank cd). -/
abbrev CondI (da db dc dd : Nat) : Prop := min da dd ≤ min (min (rk da db) (rk db dc)) (rk dc dd)

/-- (F) of T11: the new (a, d) has rank min(rank ab, rank bc, rank cd), i.e. it is a full pair at the channel's
rank. -/
abbrev CondF (da db dc dd : Nat) : Prop := rk da dd = min (min (rk da db) (rk db dc)) (rk dc dd)

/-- (L) of T11: each of a, b, c, d moves to a link of rank at most that of the link it leaves. -/
abbrev CondL (da db dc dd : Nat) : Prop :=
  rk db dc ≤ rk da db ∧ rk db dc ≤ rk dc dd ∧ rk da dd ≤ rk da db ∧ rk da dd ≤ rk dc dd

/-- The product of the ranks of the two consumed links (the exponential of their total log rank). -/
def before (da db dc dd : Nat) : Nat := rk da db * rk dc dd

/-- The product of the ranks of the two produced links. -/
def after (da db dc dd : Nat) : Nat := rk db dc * rk da dd

/-- The total-only interpretation of "adds none": the total log rank does not increase (as products). -/
abbrev TotalOnly (da db dc dd : Nat) : Prop := after da db dc dd ≤ before da db dc dd

/-- The 81 dimension tuples (d_a, d_b, d_c, d_d) ∈ {2, 3, 4}⁴. -/
def tuples : List (Nat × Nat × Nat × Nat) :=
  Dims.flatMap fun da => Dims.flatMap fun db => Dims.flatMap fun dc => Dims.map fun dd => (da, db, dc, dd)

/-- LOCALITY: the distilled qudits b and c share a neighbour. -/
def Local (w : Network) (b c : Nat) : Prop := ∃ n, has w b n = true ∧ has w c n = true

/-- The link has a ququart end. -/
def touches4 (dim : Nat → Nat) (l : Link) : Bool := dim l.1 == 4 || dim l.2 == 4

/-- A hub is a ququart joined to a qutrit. -/
def IsHub (dim : Nat → Nat) (w : Network) (v : Nat) : Prop :=
  dim v = 4 ∧ ∃ l ∈ w, meets v l = true ∧ (dim l.1 = 3 ∨ dim l.2 = 3)

/-- Every link at `v` has rank at most `k`. -/
def RankBound (dim : Nat → Nat) (w : Network) (v k : Nat) : Prop :=
  ∀ l ∈ w, meets v l = true → rk (dim l.1) (dim l.2) ≤ k

/-- `v` is a vertex of the triangle {A, B, C}. -/
abbrev Vtx (A B C v : Nat) : Prop := v = A ∨ v = B ∨ v = C

/-- A set of qudits is closed in a network: no link joins it to its complement. -/
def Closed (w : Network) (S : Nat → Prop) : Prop := ∀ l ∈ w, (S l.1 ↔ S l.2)

/-! ## C2. List lemmas -/

theorem joins_iff (x y : Nat) (l : Link) :
    joins x y l = true ↔ (l.1 = x ∧ l.2 = y) ∨ (l.1 = y ∧ l.2 = x) := by
  simp [joins]

theorem has_iff (w : Network) (x y : Nat) : has w x y = true ↔ ∃ l ∈ w, joins x y l = true := by
  simp [has]

theorem has_comm (w : Network) (x y : Nat) : has w x y = has w y x := by
  have : joins x y = joins y x := by funext l; simp [joins, Bool.or_comm]
  simp [has, this]

theorem rk_comm (x y : Nat) : rk x y = rk y x := Nat.min_comm x y

/-- Erasing the first element satisfying `q`, when one does, leaves a permutation of the list without it. -/
theorem perm_eraseP {α : Type} (q : α → Bool) (l : List α) (h : l.any q = true) :
    ∃ x, q x = true ∧ l.Perm (x :: l.eraseP q) := by
  obtain ⟨y, hy, hqy⟩ := List.any_eq_true.mp h
  obtain ⟨x, l₁, l₂, -, hx, e₁, e₂⟩ := List.exists_of_eraseP hy hqy
  refine ⟨x, hx, ?_⟩
  rw [e₂, e₁]
  exact List.perm_middle

/-- Erasing an element that fails `p` does not change the filter by `p`. -/
theorem filter_eraseP {α : Type} (p q : α → Bool) (h : ∀ y, q y = true → p y = false) :
    ∀ l : List α, (l.eraseP q).filter p = l.filter p
  | [] => rfl
  | x :: xs => by
    by_cases hx : q x = true
    · rw [List.eraseP_cons_of_pos hx, List.filter_cons_of_neg (by simp [h x hx])]
    · rw [List.eraseP_cons_of_neg hx, List.filter_cons, List.filter_cons, filter_eraseP p q h xs]

/-- The two links an admissible swap consumes are in the network, and the network is a permutation of them followed by
the links the swap keeps. -/
theorem swap_split (w : Network) (a b c d : Nat) (h : Admissible w a b c d) :
    ∃ x y, joins a b x = true ∧ joins c d y = true ∧
      w.Perm (x :: y :: (w.eraseP (joins a b)).eraseP (joins c d)) := by
  obtain ⟨x, hx, px⟩ := perm_eraseP (joins a b) w h.has_ab
  have h2 : (w.eraseP (joins a b)).any (joins c d) = true := by
    obtain ⟨y, hy, hqy⟩ := List.any_eq_true.mp h.has_cd
    refine List.any_eq_true.mpr ⟨y, (List.mem_eraseP_of_neg ?_).mpr hy, hqy⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.distinct
    rw [joins_iff] at hqy
    rw [joins_iff]
    omega
  obtain ⟨y, hy, py⟩ := perm_eraseP (joins c d) _ h2
  exact ⟨x, y, hx, hy, px.trans (List.Perm.cons x py)⟩

theorem mem_kept {w : Network} {a b c d : Nat} {l : Link}
    (hl : l ∈ (w.eraseP (joins a b)).eraseP (joins c d)) : l ∈ w :=
  List.mem_of_mem_eraseP (List.mem_of_mem_eraseP hl)

/-! ## C3. The bookkeeping of the swap (general: arbitrary networks, arbitrary dimensions) -/

/-- The indicator count of the four ends: the two new links meet v as often as the two old ones. -/
theorem ends_balance (a b c d v : Nat) (x y : Link) (hx : joins a b x = true) (hy : joins c d y = true)
    (h : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    (if meets v (a, d) = true then 1 else 0) + (if meets v (b, c) = true then 1 else 0) =
      (if meets v y = true then 1 else 0) + (if meets v x = true then 1 else 0) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  rw [joins_iff] at hx hy
  simp only at hx hy
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [meets] <;>
    by_cases ha : x1 = v <;> by_cases hb : x2 = v <;> by_cases hc : y1 = v <;> by_cases hd : y2 = v <;>
    simp [ha, hb, hc, hd] <;> omega

/-- T2. Every qudit keeps its number of links. -/
theorem degree_swap (w : Network) (a b c d : Nat) (h : Admissible w a b c d) (v : Nat) :
    degree (swap w a b c d) v = degree w v := by
  obtain ⟨x, y, hx, hy, hp⟩ := swap_split w a b c d h
  unfold degree swap
  rw [hp.countP_eq, List.countP_cons, List.countP_cons, List.countP_cons, List.countP_cons]
  have := ends_balance a b c d v x y hx hy h.distinct
  omega

/-- T2, corollary. The number of links is unchanged. -/
theorem length_swap (w : Network) (a b c d : Nat) (h : Admissible w a b c d) :
    (swap w a b c d).length = w.length := by
  obtain ⟨x, y, -, -, hp⟩ := swap_split w a b c d h
  rw [hp.length_eq]
  simp [swap]

/-- T4. The multiset of link ends is unchanged: each link contributes its two ends, and a swap re-partners
them without creating or removing any. -/
theorem ends_swap (w : Network) (a b c d : Nat) (h : Admissible w a b c d) :
    (ends (swap w a b c d)).Perm (ends w) := by
  obtain ⟨⟨x1, x2⟩, ⟨y1, y2⟩, hx, hy, hp⟩ := swap_split w a b c d h
  refine List.Perm.trans ?_ (hp.flatMap_right (fun l : Link => [l.1, l.2])).symm
  unfold ends swap
  rw [joins_iff] at hx hy
  simp only at hx hy
  rw [List.perm_iff_count]
  intro v
  simp only [List.flatMap_cons, List.count_append, List.count_cons, List.count_nil]
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- T1. No qudit is created or destroyed: the qudits that carry a link are the same before and after. (The
dimensions are a function `dim` that the swap does not touch, so the number of each dimension is unchanged by
definition.) -/
theorem qudits_swap (w : Network) (a b c d : Nat) (h : Admissible w a b c d) (v : Nat) :
    v ∈ ends (swap w a b c d) ↔ v ∈ ends w :=
  (ends_swap w a b c d h).mem_iff

/-- T5. If none of a, b, c, d is a ququart, the links with a ququart end are unchanged (as a list, in order).
This holds for the swap on every network, admissible or not. -/
theorem weak_only (w : Network) (dim : Nat → Nat) (a b c d : Nat)
    (h4 : dim a ≠ 4 ∧ dim b ≠ 4 ∧ dim c ≠ 4 ∧ dim d ≠ 4) :
    (swap w a b c d).filter (touches4 dim) = w.filter (touches4 dim) := by
  obtain ⟨ha, hb, hc, hd⟩ := h4
  have key : ∀ x y, dim x ≠ 4 → dim y ≠ 4 → ∀ l, joins x y l = true → touches4 dim l = false := by
    intro x y hx hy l hl
    rw [joins_iff] at hl
    rcases hl with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [touches4, e1, e2, hx, hy]
  unfold swap
  rw [List.filter_cons_of_neg (by simp [touches4, hb, hc]),
    List.filter_cons_of_neg (by simp [touches4, ha, hd]),
    filter_eraseP _ _ (key c d hc hd), filter_eraseP _ _ (key a b ha hb)]

/-- T5, corollary. If none of a, b, c, d is a ququart, the hubs are unchanged, and so is their number g. -/
theorem hubs_swap (w : Network) (dim : Nat → Nat) (a b c d : Nat)
    (h4 : dim a ≠ 4 ∧ dim b ≠ 4 ∧ dim c ≠ 4 ∧ dim d ≠ 4) (v : Nat) :
    IsHub dim (swap w a b c d) v ↔ IsHub dim w v := by
  have hf := weak_only w dim a b c d h4
  have t : ∀ l, dim v = 4 → meets v l = true → touches4 dim l = true := by
    intro l hv hm
    simp only [meets, Bool.or_eq_true, beq_iff_eq] at hm
    rcases hm with e | e <;> simp [touches4, e, hv]
  constructor
  · rintro ⟨hv, l, hl, hm, h3⟩
    have hl' : l ∈ (swap w a b c d).filter (touches4 dim) := List.mem_filter.mpr ⟨hl, t l hv hm⟩
    rw [hf] at hl'
    exact ⟨hv, l, (List.mem_filter.mp hl').1, hm, h3⟩
  · rintro ⟨hv, l, hl, hm, h3⟩
    have hl' : l ∈ w.filter (touches4 dim) := List.mem_filter.mpr ⟨hl, t l hv hm⟩
    rw [← hf] at hl'
    exact ⟨hv, l, (List.mem_filter.mp hl').1, hm, h3⟩

/-- An admissible swap maps a simple network (no loop, no link twice) to a simple network. -/
theorem simple_swap (w : Network) (a b c d : Nat) (hs : Simple w) (h : Admissible w a b c d) :
    Simple (swap w a b c d) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.distinct
  obtain ⟨hloop, hpw⟩ := hs
  have absent : ∀ x y, has w x y = false → ∀ m ∈ w, joins x y m = false := by
    intro x y hxy m hm
    cases e : joins x y m
    · rfl
    · have : has w x y = true := (has_iff w x y).mpr ⟨m, hm, e⟩
      rw [hxy] at this; contradiction
  refine ⟨?_, ?_⟩
  · intro l hl
    simp only [swap, List.mem_cons] at hl
    rcases hl with rfl | rfl | hl
    · exact h4
    · exact h3
    · exact hloop l (mem_kept hl)
  · unfold swap
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, ?_⟩⟩
    · intro m hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · cases e : joins b c (a, d)
        · rfl
        · rw [joins_iff] at e; simp only at e; omega
      · exact absent b c h.no_bc m (mem_kept hm)
    · intro m hm
      exact absent a d h.no_ad m (mem_kept hm)
    · exact hpw.sublist (List.eraseP_sublist.trans List.eraseP_sublist)

/-! ## C4. The conditions on the rank, on the four dimensions of a swap -/

/-- T3 (iii) and (iv). (iii): a and d qubits, b and c ququarts. Condition (i) holds, the product of the ranks
grows from 4 to 8 (the total log rank from 2 log 2 to 3 log 2), and rank C rejects the swap. (iv): d_a = 2,
d_b = d_c = d_d = 3. Condition (i) holds, the product is unchanged (6 both ways), (F) holds, and rank C still
rejects the swap. -/
theorem t3_examples :
    (CondI 2 4 4 2 ∧ before 2 4 4 2 = 4 ∧ after 2 4 4 2 = 8 ∧ ¬ RankC 2 4 4 2) ∧
    (CondI 2 3 3 3 ∧ before 2 3 3 3 = 6 ∧ after 2 3 3 3 = 6 ∧ CondF 2 3 3 3 ∧ ¬ RankC 2 3 3 3) := by
  decide +kernel

/-- T8. Under rank C, each new link at a qudit has rank at most that of the link it gives up:
a at (a, d) against (a, b), b at (b, c) against (a, b), c at (b, c) against (c, d), d at (a, d) against (c, d).
For all natural dimensions, not only {2, 3, 4}. -/
theorem ranks_never_rise (da db dc dd : Nat) (h : RankC da db dc dd) :
    rk da dd ≤ rk da db ∧ rk db dc ≤ rk da db ∧ rk db dc ≤ rk dc dd ∧ rk da dd ≤ rk dc dd := by
  unfold RankC at h
  omega

/-- T11. Rank C holds iff (F) and (L). For all natural dimensions, so in particular on the 81 tuples. -/
theorem rankC_iff (da db dc dd : Nat) : RankC da db dc dd ↔ CondF da db dc dd ∧ CondL da db dc dd := by
  unfold RankC CondF CondL
  constructor <;> intro h <;> omega

/-- T3 (ii). Under rank C the product of the ranks does not increase (Σ log rank does not increase). -/
theorem adds_none (da db dc dd : Nat) (h : RankC da db dc dd) : after da db dc dd ≤ before da db dc dd := by
  obtain ⟨-, h2, -, h4⟩ := ranks_never_rise da db dc dd h
  exact Nat.mul_le_mul h2 h4

/-- T3 (ii), equality: on the 81 tuples, under rank C the product is unchanged exactly when
rank ab = rank cd = r. -/
theorem adds_none_eq :
    ∀ da ∈ Dims, ∀ db ∈ Dims, ∀ dc ∈ Dims, ∀ dd ∈ Dims, RankC da db dc dd →
      (after da db dc dd = before da db dc dd ↔ rk da db = rk db dc ∧ rk dc dd = rk db dc) := by
  decide +kernel

/-- The list `tuples` is {2, 3, 4}⁴: 81 distinct tuples, and a tuple is in it iff each entry is in {2, 3, 4}. -/
theorem tuples_spec : tuples.length = 81 ∧ tuples.Nodup ∧
    ∀ da db dc dd : Nat, (da, db, dc, dd) ∈ tuples ↔ da ∈ Dims ∧ db ∈ Dims ∧ dc ∈ Dims ∧ dd ∈ Dims := by
  refine ⟨by decide +kernel, by decide +kernel, fun da db dc dd => ?_⟩
  simp only [tuples, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h1, _, h2, _, h3, _, h4, rfl, rfl, rfl, rfl⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨da, h1, db, h2, dc, h3, dd, h4, rfl, rfl, rfl, rfl⟩

/-- T11, the total-only interpretation. Rank C implies (F) and the total-only condition, for all natural dimensions.
On the 81 tuples, "(F) and total-only" agrees with rank C on exactly 65 and the 16 others are listed; they are
all tuples that "(F) and total-only" allows and rank C rejects. The total-only condition alone agrees with rank C
on 49. -/
theorem total_only :
    (∀ da db dc dd : Nat, RankC da db dc dd → CondF da db dc dd ∧ TotalOnly da db dc dd) ∧
    (tuples.filter fun (da, db, dc, dd) =>
      decide ((CondF da db dc dd ∧ TotalOnly da db dc dd) ↔ RankC da db dc dd)).length = 65 ∧
    (tuples.filter fun (da, db, dc, dd) =>
      !decide ((CondF da db dc dd ∧ TotalOnly da db dc dd) ↔ RankC da db dc dd)) =
      [(2, 3, 3, 3), (2, 3, 3, 4), (2, 3, 4, 3), (2, 3, 4, 4), (2, 4, 3, 3), (2, 4, 3, 4), (2, 4, 4, 4),
       (3, 3, 3, 2), (3, 3, 4, 2), (3, 4, 3, 2), (3, 4, 4, 4), (4, 3, 3, 2), (4, 3, 4, 2), (4, 4, 3, 2),
       (4, 4, 4, 2), (4, 4, 4, 3)] ∧
    (tuples.filter fun (da, db, dc, dd) => decide (TotalOnly da db dc dd ↔ RankC da db dc dd)).length = 49 := by
  refine ⟨fun da db dc dd h => ⟨((rankC_iff da db dc dd).mp h).1, adds_none da db dc dd h⟩, ?_, ?_, ?_⟩ <;>
    decide +kernel

/-- T12. Under rank C and the reach rule, the produced links (b, c), (a, d) have at least as many dark links as the consumed (a, b), (c, d).
Finite check over the 81 tuples. -/
theorem darkness_never_falls :
    ∀ da ∈ Dims, ∀ db ∈ Dims, ∀ dc ∈ Dims, ∀ dd ∈ Dims, RankC da db dc dd → Reach da db dc dd →
      dark da db + dark dc dd ≤ dark db dc + dark da dd := by
  decide +kernel

/-- T8, corollary. Under rank C, a qudit whose links all have rank ≤ k keeps that property. With k = 2: a qudit
with no rank-3 link never gains one, so a ququart with only (2,4) links never becomes a hub. -/
theorem rank_bound_kept (w : Network) (dim : Nat → Nat) (a b c d v k : Nat) (h : Admissible w a b c d)
    (hC : RankC (dim a) (dim b) (dim c) (dim d)) (hk : RankBound dim w v k) :
    RankBound dim (swap w a b c d) v k := by
  obtain ⟨r1, r2, r3, r4⟩ := ranks_never_rise _ _ _ _ hC
  -- the rank of a consumed link, taken from the link found in the network
  have bound : ∀ x y, has w x y = true → (v = x ∨ v = y) → rk (dim x) (dim y) ≤ k := by
    intro x y hxy hv
    obtain ⟨⟨l1, l2⟩, hl, hj⟩ := (has_iff w x y).mp hxy
    rw [joins_iff] at hj
    simp only at hj
    have hm : meets v (l1, l2) = true := by
      simp only [meets, Bool.or_eq_true, beq_iff_eq]; omega
    have := hk _ hl hm
    simp only at this
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · rw [rk_comm]; exact this
  intro l hl hm
  simp only [swap, List.mem_cons] at hl
  rcases hl with rfl | rfl | hl
  · simp only [meets, Bool.or_eq_true, beq_iff_eq] at hm
    rcases hm with e | e
    · have := bound a b h.has_ab (Or.inr e.symm); simp only; omega
    · have := bound c d h.has_cd (Or.inl e.symm); simp only; omega
  · simp only [meets, Bool.or_eq_true, beq_iff_eq] at hm
    rcases hm with e | e
    · have := bound a b h.has_ab (Or.inl e.symm); simp only; omega
    · have := bound c d h.has_cd (Or.inr e.symm); simp only; omega
  · exact hk l (mem_kept hl) hm

/-! ## C5. The core lemma -/

theorem slots_ge : ∀ l : List Nat, (∀ x ∈ l, 3 ≤ x) → l.length ≤ (l.map (· - 2)).sum
  | [], _ => by simp
  | y :: ys, h => by
    have hy := h y (by simp)
    have := slots_ge ys (fun z hz => h z (by simp [hz]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem slots_ge_mem : ∀ l : List Nat, (∀ x ∈ l, 3 ≤ x) → ∀ x ∈ l, (x - 2) + (l.length - 1) ≤ (l.map (· - 2)).sum
  | [], _, x, hx => by simp at hx
  | y :: ys, h, x, hx => by
    have hy := h y (by simp)
    have hys : ∀ z ∈ ys, 3 ≤ z := fun z hz => h z (by simp [hz])
    have hlen := slots_ge ys hys
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · have := slots_ge_mem ys hys x hx'
      have : 0 < ys.length := List.length_pos_of_mem hx'
      omega

/-- T6, the core lemma. For n ≥ 3 sites, each of dimension d ≥ 3, whose slots off the cycle Σ (d − 2) total 3:
there are exactly three sites, each a qutrit. General: any list of naturals. -/
theorem core_lemma (l : List Nat) (hlen : 3 ≤ l.length) (h3 : ∀ x ∈ l, 3 ≤ x)
    (hsum : (l.map (· - 2)).sum = 3) : l.length = 3 ∧ ∀ x ∈ l, x = 3 := by
  have := slots_ge l h3
  refine ⟨by omega, fun x hx => ?_⟩
  have := slots_ge_mem l h3 x hx
  have := h3 x hx
  omega

/-! ## C6. Core protection and closed components -/

theorem tri_has (w : Network) (A B C : Nat) (htri : has w A B = true ∧ has w B C = true ∧ has w C A = true)
    (x y : Nat) (hx : Vtx A B C x) (hy : Vtx A B C y) (hxy : x ≠ y) : has w x y = true := by
  obtain ⟨t1, t2, t3⟩ := htri
  unfold Vtx at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact absurd rfl hxy | assumption | (rw [has_comm]; assumption)

/-- The far-end case: a qutrit-qutrit link (a, b) with (c, d) of rank ≤ 2 cannot be consumed. -/
theorem cut_far (da db dc dd : Nat) (ha : da = 3) (hb : db = 3) (hcd : rk dc dd ≤ 2)
    (hC : RankC da db dc dd) (hR : Reach da db dc dd) : False := by
  subst ha hb
  unfold RankC rk at hC
  unfold rk at hcd
  unfold Reach Measurable at hR
  have hc : dc ≤ 2 := by omega
  have := (hR (by omega)).1
  omega

/-- The other case: a qutrit-qutrit link (c, d) with (a, b) of rank ≤ 2 cannot be consumed. -/
theorem cut_near (da db dc dd : Nat) (hc : dc = 3) (hd : dd = 3) (hab : rk da db ≤ 2)
    (hC : RankC da db dc dd) (hR : Reach da db dc dd) : False := by
  subst hc hd
  unfold RankC rk at hC
  unfold rk at hab
  unfold Reach Measurable at hR
  have hb : db ≤ 2 := by omega
  have := (hR (by omega)).2
  omega

/-- T9, general form. Let A, B, C be pairwise linked qutrits, and let every link of rank ≥ 3 have an end in
{A, B, C}. Then no admissible swap obeying rank C and the reach rule consumes a link between two of A, B, C.
No hypothesis on the other dimensions is needed. -/
theorem core_protected (w : Network) (dim : Nat → Nat) (A B C a b c d : Nat)
    (hq : dim A = 3 ∧ dim B = 3 ∧ dim C = 3)
    (htri : has w A B = true ∧ has w B C = true ∧ has w C A = true)
    (hcls : ∀ l ∈ w, 3 ≤ rk (dim l.1) (dim l.2) → Vtx A B C l.1 ∨ Vtx A B C l.2)
    (h : Admissible w a b c d) (hC : RankC (dim a) (dim b) (dim c) (dim d))
    (hR : Reach (dim a) (dim b) (dim c) (dim d)) :
    ¬ (Vtx A B C a ∧ Vtx A B C b) ∧ ¬ (Vtx A B C c ∧ Vtx A B C d) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.distinct
  have vdim : ∀ v, Vtx A B C v → dim v = 3 := by
    intro v hv
    rcases hv with rfl | rfl | rfl
    · exact hq.1
    · exact hq.2.1
    · exact hq.2.2
  -- a link of the network with no end in the triangle has rank ≤ 2
  have low : ∀ x y, has w x y = true → ¬ Vtx A B C x → ¬ Vtx A B C y → rk (dim x) (dim y) ≤ 2 := by
    intro x y hxy hx hy
    obtain ⟨⟨l1, l2⟩, hl, hj⟩ := (has_iff w x y).mp hxy
    rw [joins_iff] at hj
    have hc := hcls _ hl
    simp only at hj hc
    refine Decidable.byContradiction fun hlt => ?_
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hc (by omega) with e | e
      · exact hx e
      · exact hy e
    · rw [rk_comm] at hlt
      rcases hc (by omega) with e | e
      · exact hy e
      · exact hx e
  constructor
  · rintro ⟨ha, hb⟩
    have hc : ¬ Vtx A B C c := fun hc => by
      have := tri_has w A B C htri b c hb hc h4
      rw [h.no_bc] at this
      contradiction
    have hd : ¬ Vtx A B C d := fun hd => by
      have := tri_has w A B C htri a d ha hd h3
      rw [h.no_ad] at this
      contradiction
    exact cut_far _ _ _ _ (vdim a ha) (vdim b hb) (low c d h.has_cd hc hd) hC hR
  · rintro ⟨hc, hd⟩
    have ha : ¬ Vtx A B C a := fun ha => by
      have := tri_has w A B C htri a d ha hd h3
      rw [h.no_ad] at this
      contradiction
    have hb : ¬ Vtx A B C b := fun hb => by
      have := tri_has w A B C htri b c hb hc h4
      rw [h.no_bc] at this
      contradiction
    exact cut_near _ _ _ _ (vdim c hc) (vdim d hd) (low a b h.has_ab ha hb) hC hR

/-- T9, in its triangle form. A network whose links are the qutrit triangle {A, B, C}, (3,4) links (H_x, x) from a ququart H_x to a triangle
vertex x, and links of rank 2: no admissible swap obeying rank C and the reach rule consumes a triangle link. -/
theorem core_protected_lepton (w : Network) (dim : Nat → Nat) (A B C a b c d : Nat)
    (hq : dim A = 3 ∧ dim B = 3 ∧ dim C = 3)
    (htri : has w A B = true ∧ has w B C = true ∧ has w C A = true)
    (hnet : ∀ l ∈ w, (Vtx A B C l.1 ∧ Vtx A B C l.2) ∨ (dim l.1 = 4 ∧ Vtx A B C l.2) ∨
      (Vtx A B C l.1 ∧ dim l.2 = 4) ∨ rk (dim l.1) (dim l.2) = 2)
    (h : Admissible w a b c d) (hC : RankC (dim a) (dim b) (dim c) (dim d))
    (hR : Reach (dim a) (dim b) (dim c) (dim d)) :
    ¬ (Vtx A B C a ∧ Vtx A B C b) ∧ ¬ (Vtx A B C c ∧ Vtx A B C d) := by
  refine core_protected w dim A B C a b c d hq htri (fun l hl h3 => ?_) h hC hR
  rcases hnet l hl with ⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -⟩ | e
  · exact Or.inl e
  · exact Or.inr e
  · exact Or.inl e
  · omega

theorem closed_has (w : Network) (S : Nat → Prop) (hS : Closed w S) (x y : Nat) (h : has w x y = true) :
    (S x ↔ S y) := by
  obtain ⟨⟨l1, l2⟩, hl, hj⟩ := (has_iff w x y).mp h
  have := hS _ hl
  rw [joins_iff] at hj
  simp only at hj this
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact this
  · exact this.symm

/-- T10. Let S be a closed set of qudits (no link joins it to the outside). A local swap (b and c share a
neighbour) has its four qudits all in S or all outside it, and leaves S closed. If S has no free slot, it keeps
none, since every degree is kept (T2). So no swap joins such a component to anything outside it. -/
theorem closed_kept (w : Network) (dim : Nat → Nat) (S : Nat → Prop) (a b c d : Nat) (hS : Closed w S)
    (h : Admissible w a b c d) (hloc : Local w b c) :
    ((S a ∧ S b ∧ S c ∧ S d) ∨ (¬ S a ∧ ¬ S b ∧ ¬ S c ∧ ¬ S d)) ∧ Closed (swap w a b c d) S ∧
    ((∀ v, S v → degree w v = dim v) → ∀ v, S v → degree (swap w a b c d) v = dim v) := by
  obtain ⟨n, hbn, hcn⟩ := hloc
  have e1 := closed_has w S hS a b h.has_ab
  have e2 : S b ↔ S c := (closed_has w S hS b n hbn).trans (closed_has w S hS c n hcn).symm
  have e3 := closed_has w S hS c d h.has_cd
  refine ⟨?_, ?_, ?_⟩
  · by_cases hb : S b
    · exact Or.inl ⟨e1.mpr hb, hb, e2.mp hb, e3.mp (e2.mp hb)⟩
    · exact Or.inr ⟨fun ha => hb (e1.mp ha), hb, fun hc => hb (e2.mpr hc), fun hd => hb (e2.mpr (e3.mpr hd))⟩
  · intro l hl
    simp only [swap, List.mem_cons] at hl
    rcases hl with rfl | rfl | hl
    · exact e2
    · exact e1.trans (e2.trans e3)
    · exact hS l (mem_kept hl)
  · intro hfull v hv
    rw [degree_swap w a b c d h v]
    exact hfull v hv

/-! ## C8. The main theorem and the axiom report -/

/-- MAIN THEOREM. With the definitions of C1 and no other hypothesis: an admissible swap keeps every degree,
the number of links, the multiset of link ends, the qudits that carry a link, and simplicity (T1, T2, T4); a swap
none of whose qudits is a ququart keeps the links at ququarts and the hubs (T5); the examples of T3 (iii) and (iv);
rank C never raises the product of the ranks, and on the 81 tuples keeps it exactly when rank ab = rank cd = r
(T3 (ii)); under rank C no qudit's link rank rises (T8) and a rank bound is kept; rank C is (F) and (L) (T11); rank C
implies (F) and total-only, which agree with it on 65 of the 81 tuples (the 16 others listed), and total-only alone
on 49; under rank C and the reach rule darkness never falls (T12); the core lemma (T6); core protection, in general
form and in its triangle form (T9); and closed components under local swaps (T10). -/
theorem main :
    (∀ (w : Network) (a b c d : Nat), Admissible w a b c d →
      (∀ v, degree (swap w a b c d) v = degree w v) ∧ (swap w a b c d).length = w.length ∧
      (ends (swap w a b c d)).Perm (ends w) ∧ (∀ v, v ∈ ends (swap w a b c d) ↔ v ∈ ends w) ∧
      (Simple w → Simple (swap w a b c d))) ∧
    (∀ (w : Network) (dim : Nat → Nat) (a b c d : Nat), dim a ≠ 4 ∧ dim b ≠ 4 ∧ dim c ≠ 4 ∧ dim d ≠ 4 →
      (swap w a b c d).filter (touches4 dim) = w.filter (touches4 dim) ∧
      ∀ v, IsHub dim (swap w a b c d) v ↔ IsHub dim w v) ∧
    ((CondI 2 4 4 2 ∧ before 2 4 4 2 = 4 ∧ after 2 4 4 2 = 8 ∧ ¬ RankC 2 4 4 2) ∧
      (CondI 2 3 3 3 ∧ before 2 3 3 3 = 6 ∧ after 2 3 3 3 = 6 ∧ CondF 2 3 3 3 ∧ ¬ RankC 2 3 3 3)) ∧
    (∀ da db dc dd : Nat, RankC da db dc dd → after da db dc dd ≤ before da db dc dd) ∧
    (∀ da ∈ Dims, ∀ db ∈ Dims, ∀ dc ∈ Dims, ∀ dd ∈ Dims, RankC da db dc dd →
      (after da db dc dd = before da db dc dd ↔ rk da db = rk db dc ∧ rk dc dd = rk db dc)) ∧
    (∀ da db dc dd : Nat, RankC da db dc dd →
      rk da dd ≤ rk da db ∧ rk db dc ≤ rk da db ∧ rk db dc ≤ rk dc dd ∧ rk da dd ≤ rk dc dd) ∧
    (∀ (w : Network) (dim : Nat → Nat) (a b c d v k : Nat), Admissible w a b c d →
      RankC (dim a) (dim b) (dim c) (dim d) → RankBound dim w v k → RankBound dim (swap w a b c d) v k) ∧
    (∀ da db dc dd : Nat, RankC da db dc dd ↔ CondF da db dc dd ∧ CondL da db dc dd) ∧
    (tuples.length = 81 ∧ tuples.Nodup ∧
      ∀ da db dc dd : Nat, (da, db, dc, dd) ∈ tuples ↔ da ∈ Dims ∧ db ∈ Dims ∧ dc ∈ Dims ∧ dd ∈ Dims) ∧
    ((∀ da db dc dd : Nat, RankC da db dc dd → CondF da db dc dd ∧ TotalOnly da db dc dd) ∧
      (tuples.filter fun (da, db, dc, dd) =>
        decide ((CondF da db dc dd ∧ TotalOnly da db dc dd) ↔ RankC da db dc dd)).length = 65 ∧
      (tuples.filter fun (da, db, dc, dd) =>
        !decide ((CondF da db dc dd ∧ TotalOnly da db dc dd) ↔ RankC da db dc dd)) =
        [(2, 3, 3, 3), (2, 3, 3, 4), (2, 3, 4, 3), (2, 3, 4, 4), (2, 4, 3, 3), (2, 4, 3, 4), (2, 4, 4, 4),
         (3, 3, 3, 2), (3, 3, 4, 2), (3, 4, 3, 2), (3, 4, 4, 4), (4, 3, 3, 2), (4, 3, 4, 2), (4, 4, 3, 2),
         (4, 4, 4, 2), (4, 4, 4, 3)] ∧
      (tuples.filter fun (da, db, dc, dd) => decide (TotalOnly da db dc dd ↔ RankC da db dc dd)).length = 49) ∧
    (∀ da ∈ Dims, ∀ db ∈ Dims, ∀ dc ∈ Dims, ∀ dd ∈ Dims, RankC da db dc dd → Reach da db dc dd →
      dark da db + dark dc dd ≤ dark db dc + dark da dd) ∧
    (∀ l : List Nat, 3 ≤ l.length → (∀ x ∈ l, 3 ≤ x) → (l.map (· - 2)).sum = 3 →
      l.length = 3 ∧ ∀ x ∈ l, x = 3) ∧
    (∀ (w : Network) (dim : Nat → Nat) (A B C a b c d : Nat),
      dim A = 3 ∧ dim B = 3 ∧ dim C = 3 → has w A B = true ∧ has w B C = true ∧ has w C A = true →
      (∀ l ∈ w, 3 ≤ rk (dim l.1) (dim l.2) → Vtx A B C l.1 ∨ Vtx A B C l.2) →
      Admissible w a b c d → RankC (dim a) (dim b) (dim c) (dim d) → Reach (dim a) (dim b) (dim c) (dim d) →
      ¬ (Vtx A B C a ∧ Vtx A B C b) ∧ ¬ (Vtx A B C c ∧ Vtx A B C d)) ∧
    (∀ (w : Network) (dim : Nat → Nat) (A B C a b c d : Nat),
      dim A = 3 ∧ dim B = 3 ∧ dim C = 3 → has w A B = true ∧ has w B C = true ∧ has w C A = true →
      (∀ l ∈ w, (Vtx A B C l.1 ∧ Vtx A B C l.2) ∨ (dim l.1 = 4 ∧ Vtx A B C l.2) ∨
        (Vtx A B C l.1 ∧ dim l.2 = 4) ∨ rk (dim l.1) (dim l.2) = 2) →
      Admissible w a b c d → RankC (dim a) (dim b) (dim c) (dim d) → Reach (dim a) (dim b) (dim c) (dim d) →
      ¬ (Vtx A B C a ∧ Vtx A B C b) ∧ ¬ (Vtx A B C c ∧ Vtx A B C d)) ∧
    (∀ (w : Network) (dim : Nat → Nat) (S : Nat → Prop) (a b c d : Nat), Closed w S → Admissible w a b c d →
      Local w b c →
      ((S a ∧ S b ∧ S c ∧ S d) ∨ (¬ S a ∧ ¬ S b ∧ ¬ S c ∧ ¬ S d)) ∧ Closed (swap w a b c d) S ∧
      ((∀ v, S v → degree w v = dim v) → ∀ v, S v → degree (swap w a b c d) v = dim v)) := by
  refine ⟨fun w a b c d h => ⟨degree_swap w a b c d h, length_swap w a b c d h, ends_swap w a b c d h,
      qudits_swap w a b c d h, fun hs => simple_swap w a b c d hs h⟩,
    fun w dim a b c d h4 => ⟨weak_only w dim a b c d h4, hubs_swap w dim a b c d h4⟩,
    t3_examples, adds_none, adds_none_eq, ranks_never_rise,
    fun w dim a b c d v k h hC hk => rank_bound_kept w dim a b c d v k h hC hk,
    rankC_iff, tuples_spec, total_only, darkness_never_falls,
    fun l hlen h3 hsum => core_lemma l hlen h3 hsum,
    fun w dim A B C a b c d hq htri hcls h hC hR => core_protected w dim A B C a b c d hq htri hcls h hC hR,
    fun w dim A B C a b c d hq htri hnet h hC hR =>
      core_protected_lepton w dim A B C a b c d hq htri hnet h hC hR,
    fun w dim S a b c d hS h hloc => closed_kept w dim S a b c d hS h hloc⟩

/-! ## C9. The condition at each site (Sec. S11, Particles; Table "Every step", where a quark holds its color)

What this section checks: the condition taken at one site, sum_j max(0, r + s_j - d) = r with each term at least one,
r the rank of the site's link toward the core, s_j the other links' (a free slot counted as a link of the site's
dimension), d the site's dimension, on every site of dimension two to four with one to three other links. With the
ranks from 1 to d it has 19 solutions among 211 sites, and on 29 more the parts sum to r with a part empty; with the
ranks the theory's links take, 2 to d, 11 among 78, and 3. A hub (d = 4, r = 3, three other links) meets it only with
ranks (2, 2, 2), so its (3,4) link meets each (2,4) link in one direction; a color qutrit with one other link passes its
rank-three link toward the core only whole, into a rank-three link; and 'none empty' is a clause of its own, the
ququart with r = 2 and other links of ranks 2 and 4, whose rank-two link takes no direction, a witness.
What rests on the paper: the condition itself, Passage's count max(0, s + s' - d) with weight one (Corollary "Passage"), and the
condition's interpretation on bodies; the enumeration (the Supplement, "Which bodies exist") is not checked here. Nat's truncated
subtraction is max(0, -). -/

/-- The part a link of rank s takes, at a site of dimension d, of the r directions its link toward the core brings. -/
def contactTerm (d r s : Nat) : Nat := r + s - d
/-- The parts' sum. -/
def contactSum (d r : Nat) (s : List Nat) : Nat := (s.map (contactTerm d r)).foldl (· + ·) 0
/-- The condition at one site: the parts sum to r, and none is empty. -/
def contact (d r : Nat) (s : List Nat) : Bool :=
  contactSum d r s == r && s.all (fun x => decide (1 ≤ contactTerm d r x))

/-- The other links' ranks, k of them from lo to d, as nondecreasing lists (the multisets). -/
def rankLists (lo d : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (rankLists lo d k).flatMap (fun l =>
      ((List.range (d + 1 - lo)).map (· + lo)).filterMap (fun x => if l.all (· ≤ x) then some (l ++ [x]) else none))

/-- The sites in scope: dimension 2 to 4, the link toward the core of rank lo to d, one to three other links. -/
def contactSites (lo : Nat) : List (Nat × Nat × List Nat) :=
  [2, 3, 4].flatMap fun d => ((List.range (d + 1 - lo)).map (· + lo)).flatMap fun r =>
    [1, 2, 3].flatMap fun k => (rankLists lo d k).map fun s => (d, r, s)

theorem contact_sites : (contactSites 1).length = 211 ∧ (contactSites 2).length = 78 := by decide +kernel

/-- A hub meets the condition only with three (2,4) links of rank two. -/
theorem hub_contact : (rankLists 1 4 3).filter (contact 4 3) = [[2, 2, 2]] := by decide +kernel

/-- A color qutrit with one other link passes its rank-three link toward the core only whole, into a rank-three link. -/
theorem color_qutrit_contact : (rankLists 1 3 1).filter (contact 3 3) = [[3]] := by decide +kernel

/-- The condition's solutions: 19 with ranks from 1, 11 with the theory's ranks, from 2. -/
theorem contact_solutions :
    ((contactSites 1).filter (fun t => contact t.1 t.2.1 t.2.2)).length = 19 ∧
    ((contactSites 2).filter (fun t => contact t.1 t.2.1 t.2.2)).length = 11 := by decide +kernel

/-- 'None empty' is a clause of its own: 29 sites (3 with the theory's ranks) whose parts sum to r with a part empty,
and a witness among the theory's, a ququart with r = 2 and other links of ranks 2 and 4. -/
theorem none_empty_needed :
    ((contactSites 1).filter (fun t => contactSum t.1 t.2.1 t.2.2 == t.2.1 && !contact t.1 t.2.1 t.2.2)).length = 29 ∧
    ((contactSites 2).filter (fun t => contactSum t.1 t.2.1 t.2.2 == t.2.1 && !contact t.1 t.2.1 t.2.2)).length = 3 ∧
    contactSum 4 2 [2, 4] = 2 ∧ contactTerm 4 2 2 = 0 ∧ contact 4 2 [2, 4] = false := by decide +kernel

end Swap

end ChainTheory
