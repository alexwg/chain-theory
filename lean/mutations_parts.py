"""Perturb the definitions of ChainTheory.lean's Parts F-N and Q one at a time and re-check the theorem each feeds.

For each case it assembles Part 0, the definitions (no theorems) of the parts the case's part uses, and the case's
part with the one perturbation, ending at the named theorem, checks that theorem by the part's own proof, and reports
whether it is still proved. The unperturbed baseline of every named theorem must hold, and every perturbation that
changes a value must make its theorem fail.
Usage: LEAN=/path/to/lean python3 mutations_parts.py [case ...]   (seconds to a few minutes per case)
"""
import os, pathlib, re, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
SPLIT = pathlib.Path(os.environ.get('LEANDIR', HERE))
ORDER = (SPLIT / 'module_order.txt').read_text().split()
def _body(p):
    """A module's text without its import lines."""
    return re.sub(r'^import [^\n]*\n', '', p.read_text(), flags=re.M)
_ALG = _body(SPLIT / 'ChainTheory' / 'Algebra.lean')
# Part 0 and the parts' number systems (the Algebra module), with namespace ChainTheory left open
PREFIX = _ALG[:_ALG.rindex('end ChainTheory')]
# every other module in the dependency order
ALL = ''.join(_body(SPLIT / 'ChainTheory' / (m + '.lean')) for m in ORDER if m != 'Algebra')
LEAN = os.environ.get('LEAN', 'lean')


def ns_text(ns):
    a = ALL.index('namespace ' + ns + '\n'); b = ALL.index('\nend ' + ns + '\n', a)
    return ALL[a:b] + '\nend ' + ns + '\n'


def defs_only(text, keep=()):
    """Keep the definitions, structures, namespaces and their ends; drop the theorems, except those whose names start
    with a prefix in `keep` (a theorem's pieces, which its proof assembles)."""
    text = re.sub(r'/-!.*?-/', '', text, flags=re.S)   # a section comment's line may start with a keyword
    blocks = re.split(r'\n(?=theorem |def |abbrev |structure |namespace |section |open |instance |inductive |end |/--|/-!|#print)', '\n' + text)
    out, doc = [], ''
    for b in blocks:
        if b.startswith('/--'):
            doc = b; continue
        if b.startswith(('def ', 'abbrev ', 'structure ', 'namespace ', 'section ', 'open ', 'instance ', 'inductive ', 'end ')
                        + tuple('theorem ' + k for k in keep)):
            out.append(doc + '\n' + b if doc else b)
        doc = ''
    return '\n'.join(out) + '\n'


def upto(text, thm):
    """The part's text up to and including the theorem `thm`, then the namespace's end."""
    ns = re.match(r'namespace (\w+)', text.strip()).group(1)
    i = text.index('\ntheorem ' + thm + ' ')
    j = text.find('\ntheorem ', i + 1)
    j = len(text) if j < 0 else j
    # keep the part's definitions, drop its earlier theorems, keep this theorem
    pre = defs_only(text[:i], keep=(thm + '_',))   # the theorem's pieces, if it is assembled from them
    chunk = text[i:j]
    k = chunk.find('\n/-')          # a doc or section comment belonging to the next declaration
    chunk = chunk[:k] if k > 0 else chunk
    chunk = chunk.split('\nend ' + ns + '\n')[0]
    return pre.rsplit('end ' + ns + '\n', 1)[0] + chunk + '\nend ' + ns + '\n'


# Part I's numbers and matrices and Part J's 2 x 2 matrices are in the Algebra module (PREFIX).
DEPS = {'Values': ['Coupling', 'Leptons'], 'GaugeGroup': ['Charge'], 'Color': [], 'QM': [], 'Spacetime': [],
        'Quarks': ['Coupling', 'Price'], 'Neutrinos': [], 'Leaves': [], 'Walk': [],
        'Cosmology': ['Coupling', 'Leptons', 'Values']}

CASES = [
 # (name, namespace, old, new, theorem)
 ('F_root_off', 'Values', 'def root (k : Nat) : Nat := isqrt (k * scale * scale)',
  'def root (k : Nat) : Nat := isqrt (k * scale * scale) + 1', 'root_brackets'),
 ('F_nucleon', 'Values', 'def nucleon : Int := Coupling.stringOutcomes 3 * Coupling.recordWays Coupling.objectWorld Coupling.objectTwoPoint',
  'def nucleon : Int := Coupling.stringOutcomes 3 * Coupling.recordWays Coupling.objectWorld Coupling.objectTwoPoint + 1', 'proton_electron'),
 ('G_dbar_sign', 'GaugeGroup', '(2, 0, -Charge.sixQ (-3) 1 1),', '(2, 0, Charge.sixQ (-3) 1 1),', 'z6'),
 ('G_lepton', 'GaugeGroup', '(0, 1, Charge.sixQ 3 (-1) 0 - 3),', '(0, 1, Charge.sixQ 3 (-1) 0 - 2),', 'hypercharges'),
 ('H_lattice', 'Color', 'decide (p.count 1 ≤ p.count 0) && decide (p.count 2 ≤ p.count 1)',
  'decide (p.count 1 ≤ p.count 0) && decide (p.count 2 ≤ p.count 0)', 'valence_lattice'),
 ('H_excess', 'Color', 'def excess (types : List Int) : Int := types.foldl (· + ·) 0',
  'def excess (types : List Int) : Int := types.foldl (· + ·) 1', 'triality'),
 ('I_root_order', 'QM', 'Mat.tabulate s L (fun i j => if (j + x) % L = i then Cyc.root s (i * k) else Cyc.zero)',
  'Mat.tabulate s L (fun i j => if (j + x) % L = i then Cyc.root L (i * k) else Cyc.zero)', 'outcomes_orthogonal_23'),
 ('I_zeta6', 'QM', '⟨p0 - p4 - p6, p1 - p5, p2 + p4, p3 + p5⟩', '⟨p0 - p4 + p6, p1 - p5, p2 + p4, p3 + p5⟩', 'outcomes_complete_44'),
 ('I_psi', 'QM', 'def psi (a b c d : Nat) : Cyc := if a = b ∧ c = d then Cyc.one else Cyc.zero',
  'def psi (a b c d : Nat) : Cyc := if a = b ∧ c = d ∧ a ≤ c then Cyc.one else Cyc.zero', 'swap_2'),
 ('J_herm', 'Spacetime', 'def herm (t x y z : Int) : M2 := ⟨⟨t + z, 0⟩, ⟨x, -y⟩, ⟨x, y⟩, ⟨t - z, 0⟩⟩',
  'def herm (t x y z : Int) : M2 := ⟨⟨t + z, 0⟩, ⟨x, y⟩, ⟨x, y⟩, ⟨t - z, 0⟩⟩', 'interval'),
 ('J_trace', 'Spacetime', '((List.range (d - 1)).map fun i => fun p q => elem i i p q - elem (i + 1) (i + 1) p q)',
  '((List.range (d - 1)).map fun i => fun p q => elem i i p q + elem (i + 1) (i + 1) p q)', 'like_ends_sl'),
 ('J_null', 'Spacetime', 'def kUp (D mu : Nat) : Int := if mu = 0 ∨ mu + 1 = D then 1 else 0',
  'def kUp (D mu : Nat) : Int := if mu = 0 then 1 else 0', 'two_in_four'),
 ('K_first_power', 'Quarks', 'def firstPowers : List Int := [85, 1125, 4455]', 'def firstPowers : List Int := [86, 1125, 4455]',
  'down_spectrum'),
 ('K_born', 'Quarks', 'def bornCarried : Int × Int := (4, 9)', 'def bornCarried : Int × Int := (1, 2)', 'balances'),
 ('L_u', 'Neutrinos', 'def u : List Int := [0, 1, 1]', 'def u : List Int := [0, 1, 2]', 'rank_two'),
 ('L_w', 'Neutrinos', 'def w : List Int := [2, 1, -1]', 'def w : List Int := [2, 1, -2]', 'tm1'),
 ('L_clock', 'Neutrinos', 'def clockZ (d : Nat) : QM.CMat := Mat.tabulate d d (fun i j => if i = j then QM.Cyc.root d i else QM.Cyc.zero)',
  'def clockZ (d : Nat) : QM.CMat := Mat.tabulate d d (fun i j => if i = j then QM.Cyc.root d (2 * i) else QM.Cyc.zero)', 'eta_order'),
 ('M_up_dock', 'Leaves', 'def up : Body := ⟨-1, 1, [1], [1], true⟩', 'def up : Body := ⟨-1, -1, [1], [1], true⟩', 'rows'),
 ('M_unit_left', 'Leaves', 'def sixq (b : Body) : Int := if b.leaves then 0 else', 'def sixq (b : Body) : Int := if b.leaves then -6 * F b else', 'rows'),
 ('M_hypercharge', 'Leaves', 'def sixY (b : Body) : Int := 3 * total b.a - 2 * total b.s', 'def sixY (b : Body) : Int := 3 * total b.a + 2 * total b.s',
  'agreement_one_string'),
 ('M_down_pairing', 'Leaves', 'pm.all fun f => twoT3 c f (-f) f == -f && twoT3 c f f f == f', 'pm.all fun f => twoT3 c f (-f) f == f && twoT3 c f f f == f',
  't3_form'),
 ('M_anti', 'Leaves', 'def anti (b : Body) : Body := ⟨-b.fs, -b.fw,', 'def anti (b : Body) : Body := ⟨-b.fs, b.fw,', 'antiparticle'),
 ('N_spin_sign', 'Walk', 'def spinU (a b1 b2 b3 : Int) : M2 := add2 (sc2 (gi a) one2) (sc2 (iI (-1)) (sdot b1 b2 b3))',
  'def spinU (a b1 b2 b3 : Int) : M2 := add2 (sc2 (gi a) one2) (sc2 (iI 1) (sdot b1 b2 b3))', 'cayley'),
 ('N_beta_sign', 'Walk', '(M4.kron (sc2 (gi (-(s * a))) pX) one2)', '(M4.kron (sc2 (gi (s * a)) pX) one2)', 'step_is_one_minus_iK'),
 ('N_tick_phase', 'Walk', 'M2.mul ⟨⟨ck, -sk⟩, GI.zero, GI.zero, ⟨ck, sk⟩⟩', 'M2.mul ⟨⟨ck, sk⟩, GI.zero, GI.zero, ⟨ck, sk⟩⟩', 'tick_trace'),
 ('N_track_dock', 'Walk', 'def track (p1 p2 p3 m : Int) : M4 := M4.add (M4.kron pZ (sdot p1 p2 p3))',
  'def track (p1 p2 p3 m : Int) : M4 := M4.add (M4.kron one2 (sdot p1 p2 p3))', 'track_square'),
 ('N_helicity', 'Walk', 'def onHelicity (P m x y : Int) : Int × Int := (P * x + m * y, m * x - P * y)',
  'def onHelicity (P m x y : Int) : Int × Int := (P * x + m * y, m * x + P * y)', 'positive_energy_state'),
 ('N_track_mass', 'Walk', '(M4.kron (sc2 (gi m) pX) one2)', '(M4.kron (sc2 (gi m) pY) one2)', 'track_on_helicity'),
 ('M_up_singlet', 'Leaves', 'def up : Body := ⟨-1, 1, [1], [1], true⟩', 'def up : Body := ⟨1, 1, [1], [1], true⟩', 'dock_patterns'),
 ('Q_omega', 'Cosmology', '(add (scale (omega 1) (ties 1 2 0 3)) (scale (omega 2) (ties 2 0 1 3)))',
  '(add (scale (omega 1) (ties 1 2 0 3)) (scale (omega 1) (ties 2 0 1 3)))', 'handednesses'),
 ('Q_sign', 'Cosmology', '(ties 2 0 1 3)', '(ties 0 2 1 3)', 'handednesses'),
 ('Q_excess', 'Cosmology', 'Cyc.mul (Cyc.ofInt handedness.length) (twoIIm (omega 1))',
  'Cyc.mul (Cyc.ofInt placements.length) (twoIIm (omega 1))', 'excess_count'),
 ('Q_pairs', 'Cosmology', '(List.range w).flatMap fun i => (List.range w).map fun j => (i, j)',
  '(List.range w).flatMap fun i => ((List.range w).filter fun j => decide (j ≠ i)).map fun j => (i, j)', 'relic_price'),
 ('Q_arm', 'Cosmology', 'def arm : Nat := Coupling.armDim true 3 2', 'def arm : Nat := Coupling.armDim false 3 2', 'relic_price'),
 ('Q_tick', 'Cosmology', 'def tilt (n : Nat) : Nat × Nat := (2 * (n - 2 + 1), n - 2 + 2)',
  'def tilt (n : Nat) : Nat × Nat := (2 * (n - 1 + 1), n - 1 + 2)', 'tick_tilt'),
 ('Q_horizon', 'Cosmology', 'Leptons.networkE.firstPower 7 * Leptons.networkE.firstPower 8', 'Leptons.networkE.firstPower 7 * Leptons.networkM.firstPower 11',
  'horizon_pairs'),
 ('Q_machin', 'Cosmology', 'def piHi : Nat := 16 * arctanHi 5 20 - 4 * arctanLo 239 20', 'def piHi : Nat := 16 * arctanHi 5 20 - 4 * arctanLo 238 20',
  'series_brackets'),
 ('Q_exponent', 'Cosmology', 'def countHi : Nat := horizonPairs * expHi exponentHi grid terms',
  'def countHi : Nat := horizonPairs * expHi (exponentHi + grid / 1000) grid terms', 'lambda_value'),
]


def assemble(ns, text, thm, prefix=None):
    deps = ''.join(defs_only(ns_text(d)) for d in DEPS[ns])
    return (PREFIX if prefix is None else prefix) + deps + upto(text, thm) + 'end ChainTheory\n'


# An error whose first line is of these kinds does not count as a refusal: a limit of Lean's was met, or the changed text is not Lean.
NOT_A_REFUSAL = re.compile(r"maximum recursion|timeout|heartbeats|memory|deep recursion|stack overflow|[Uu]nknown (identifier|constant)|unexpected|expected (token|command|term)")

def reason(out):
    """The first error that refuses the change, on one line; None if there is none."""
    errors = re.split(r"^\S*?:\d+:\d+: error(?:\([^)]*\))?: ", out, flags=re.M)[1:]
    errors = [e for e in errors if not NOT_A_REFUSAL.search(e.split("\n")[0])]
    return " ".join(re.split(r"^\S*?:\d+:\d+: ", errors[0], flags=re.M)[0].split()) if errors else None


def check(src):
    with tempfile.TemporaryDirectory() as d:
        p = pathlib.Path(d) / 'M.lean'; p.write_text(src)
        r = subprocess.run([LEAN, str(p)], capture_output=True, text=True)
        return r.returncode == 0, reason(r.stdout)


def main(names):
    bad = 0
    for name, ns, old, new, thm in CASES:
        if names and name not in names: continue
        text = ns_text(ns)
        if text.count(old) == 0 and PREFIX.count(old) == 1:   # a number system, in the Algebra module
            text1, prefix1 = text, PREFIX.replace(old, new)
        else:
            assert text.count(old) == 1, (name, text.count(old))
            text1, prefix1 = text.replace(old, new), PREFIX
        ok0, msg0 = check(assemble(ns, text, thm))
        ok1, msg1 = check(assemble(ns, text1, thm, prefix1))
        verdict = 'killed' if ok0 and not ok1 and msg1 else ('BASELINE FAILS' if not ok0 else 'SURVIVED')
        if verdict != 'killed': bad += 1
        print(f'{name:16s} {ns:11s} {thm:24s} baseline {"proved" if ok0 else "FAILED"}, perturbed {"proved" if ok1 else "fails"}: {verdict}  {(msg1 or '')[:90]}', flush=True)
    print('all perturbations killed' if not bad else f'{bad} case(s) not killed')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
