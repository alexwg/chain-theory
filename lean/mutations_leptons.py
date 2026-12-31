"""Perturb the definitions of ChainTheory.lean's Part B (the leptons) one at a time and re-check the main statement.

Keeps the file's definitions (Parts 0 and 1, the three networks, the ladder of relabelings), applies each
perturbation to Part 1, and checks the computable part of the main theorem by decide +kernel. It prints
whether that statement is still proved, and what the values of S_1, the closure, the number of fillings of the
core measured at two docks, the boosts' anticommutation with the matrix beta, the invariance of the pair ket under
each generator of SL(2,ℂ), the reversal of the boosts at a bra end, the numbers of (2,4) links of the ququart pieces
that meet the condition of Lemma "Coupling at the ends", the number of those with three (2,4) links that end in one
dock, the fillings on which the dressing by passage equals that of S_1, network M's S_1 from its two docks under each
rule for a draw, the isospin doublets of the three networks, the phase at a bra dock (Proposition "Charge"), whether
the measured ends' bra dock is the conjugate of the bra end's law (Lemma "Lorentz group at a qubit end"), and the
number of networks on the core, its corners taken up to the order of their (2,4) links, measured at two docks with one
doublet. The doublet clause runs over the seven corners up to that order, a quicker form of `one_doublet`, which the
file checks over all fifteen.
Usage: LEAN=/path/to/lean python3 mutations_leptons.py [name ...]   (under a minute per case)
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
def part(ns):
    a = ALL.index('namespace ' + ns + '\n'); b = ALL.index('\nend ' + ns + '\n', a)
    return PREFIX + ALL[a:b]
src = part('Leptons')
head, rest = src.split('/-! ## B2', 1)
# keep every definition after Part 1 (with its doc comment), drop the theorems and the axiom report
blocks = re.split(r'\n(?=/--|/-!|def |theorem |set_option |end |#print)', '\n/-! ## B2' + rest)
kept, doc = [], ''
for b in blocks:
    if b.startswith('/--'):
        doc = b
        continue
    if b.startswith('def '):
        kept.append(doc + '\n' + b)
    doc = ''
base = head + '\n'.join(kept)

tail = '''
/-- The corners up to the order of their (2,4) links, for a quicker form of `one_doublet`: a dock, a hub, a hub with
a leaf, and the ququarts with no pair. -/
def cornerRepsM : List (Option (List Beyond)) :=
  [none, some [.pair 1, .pair 0, .bare], some [.pair 1, .pair 0, .leaf], some [.bare, .bare, .bare],
    some [.bare, .bare, .leaf], some [.bare, .leaf, .leaf], some [.leaf, .leaf, .leaf]]
theorem mainT :
    (networkE.valenceOk && networkM.valenceOk && networkT.valenceOk) = true ∧
    networkE.measuredDocks.map networkE.firstPower = [67, 67] ∧ networkM.measuredDocks.map networkM.firstPower = [963, 963] ∧
    networkT.measuredDocks.map networkT.firstPower = [3969, 3969] ∧
    (networkE.closed, networkM.closed, networkT.closed) = (true, false, false) ∧
    sumOver (fun k => Mat.mulG (twoJ k) (twoJ k)) = Mat.scaleG (GI.ofInt 3) (Mat.idG 4) ∧
    Mat.mulG rotPi rotPi = Mat.scaleG (GI.neg GI.one) (Mat.idG 4) ∧
    Mat.mulG beta beta = Mat.idG 4 ∧
    [0, 1, 2].all (fun k => Mat.comm beta (twoJ k) == Mat.zeroG 4 && Mat.acomm beta (twoK k) == Mat.zeroG 4) = true ∧
    [0, 1, 2, 3].all (fun μ => [0, 1, 2, 3].all (fun ν =>
      Mat.acomm (gam μ) (gam ν) == (if μ = ν then Mat.scaleG (GI.ofInt (2 * eta μ)) (Mat.idG 4) else Mat.zeroG 4))) = true ∧
    [networkE, networkM, networkT].all restMassOk = true ∧
    fillings.filter (fun p => (build p).measuredDocks.length == 2) = ladder.map Prod.fst ∧
    ladder.all (fun r => relabels r.2 (build r.1) (generation (hubCount r.1))) = true ∧
    allFillings.all (fun p => (buildAny p).lemma1Condition == isFilled p) = true ∧
    (List.range 6).all (fun a => Mat.mulG (onPair (slGen a)) omega2 == zeroCol) = true ∧
    (List.range 6).all (fun a => Mat.comm (onPair (slGen a)) proj2 == Mat.zeroG 4) = true ∧
    [0, 1, 2].all (fun k => atBra (slGen k) == slGen k && atBra (slGen (k + 3)) == Mat.scaleG (GI.neg GI.one) (slGen (k + 3))) = true ∧
    fillings.all (fun p => (build p).measuredDocks.all (fun d => (build p).passUnpassed d == (build p).unpassed d)) = true ∧
    [0, 1, 2].all (fun k => ((networkM.measuredDocks.map (networkM.firstPowerTie k)).eraseDups.length == 1) == (k == 0)) = true ∧
    [networkE, networkM, networkT].all (fun w => w.measuredDocks.all (fun d => w.firstPowerTie 0 d == w.firstPower d)) = true ∧
    (legPatterns.filter consistent).all (fun legs =>
      (ququartPiece legs).lemma1Condition == (legs.length == 3)) = true ∧
    (legPatterns.filter (fun legs => consistent legs && legs.length == 3)).all (fun legs =>
      ((ququartPiece legs).dockCount == 3) == (legs.countP Beyond.isPair == 2)) = true ∧
    (legPatterns.filter (fun legs => consistent legs && legs.length == 3 && legs.countP Beyond.isPair == 2)).all
      (fun legs => legOrders.any (fun σ => relabels (legRelabel σ (ququartPiece legs).size) (ququartPiece legs)
        (build (if legs.contains .leaf then .hubLeaf else .hub, .dock, .dock)))) = true ∧
    cornerRepsM.all (fun a => cornerRepsM.all (fun b => cornerRepsM.all (fun c =>
      ((buildCorners a b c).measuredDocks.length == 2 && (buildCorners a b c).doublets == 1) ==
        ([cornerKind a, cornerKind b, cornerKind c].all (fun k => k ≤ 2) &&
          [cornerKind a, cornerKind b, cornerKind c].countP (· == 1) == 1)))) = true ∧
    fillings.all (fun p => buildCorners (pieceCorner p.1) (pieceCorner p.2.1) (pieceCorner p.2.2) == build p) = true ∧
    [networkE, networkM, networkT].all (fun w => w.doublets == 1) = true ∧
    atBra phaseGen = phaseGen ∧ Mat.acomm (Mat.kronG sZ I2) beta = Mat.zeroG 4 ∧
    pairDefect phaseGen (braLaw phaseGen) I2 = Mat.zeroG 2 ∧
    (List.range 6).all (fun a => conjM (braLaw (slGen a)) == atBra (slGen a)) = true := by
  decide +kernel
#eval (networkE.measuredDocks.map networkE.firstPower, networkM.measuredDocks.map networkM.firstPower, networkT.measuredDocks.map networkT.firstPower,
  (networkE.closed, networkM.closed, networkT.closed), (fillings.filter (fun p => (build p).measuredDocks.length == 2)).length,
  [0, 1, 2].all (fun k => Mat.acomm beta (twoK k) == Mat.zeroG 4),
  (List.range 6).map (fun a => Mat.mulG (onPair (slGen a)) omega2 == zeroCol),
  [0, 1, 2].all (fun k => atBra (slGen (k + 3)) == Mat.scaleG (GI.neg GI.one) (slGen (k + 3))),
  ((legPatterns.filter consistent).filter (fun legs => (ququartPiece legs).lemma1Condition)).map List.length,
  ((legPatterns.filter (fun legs => consistent legs && legs.length == 3)).filter
    (fun legs => (ququartPiece legs).dockCount == 3)).length,
  (fillings.filter (fun p => (build p).measuredDocks.all (fun d => (build p).passUnpassed d == (build p).unpassed d))).length,
  [0, 1, 2].map (fun k => networkM.measuredDocks.map (networkM.firstPowerTie k)),
  [networkE, networkM, networkT].map Network.doublets, atBra phaseGen == phaseGen,
  (List.range 6).all (fun a => conjM (braLaw (slGen a)) == atBra (slGen a)),
  ((cornerRepsM.flatMap (fun a => cornerRepsM.flatMap (fun b => cornerRepsM.map (fun c => buildCorners a b c)))).filter
    (fun w => w.measuredDocks.length == 2 && w.doublets == 1)).length)
end Leptons
end ChainTheory
'''

UNPASSED = '''  let passed := match nearest with
    | [h] => if w.distTo entry (w.inlegSite h) + 1 == m then 1 else 0
    | _ => 0'''
M = {
    'BASE': [],
    'measurement_bound_4': [('decide (g.1 * g.2 ≤ 6)', 'decide (g.1 * g.2 ≤ 4)')],
    'measurement_bound_8': [('decide (g.1 * g.2 ≤ 6)', 'decide (g.1 * g.2 ≤ 8)')],
    'passage_d_plus_1': [("decide (w.supp k + w.supp k' ≥ w.dim s + 2)", "decide (w.supp k + w.supp k' ≥ w.dim s + 1)")],
    'passage_d_plus_3': [("decide (w.supp k + w.supp k' ≥ w.dim s + 2)", "decide (w.supp k + w.supp k' ≥ w.dim s + 3)")],
    'no_in_leg_passed': [(UNPASSED, '  let passed := 0')],
    'tie_passes_one': [(UNPASSED, '''  let passed := match nearest with
    | h :: _ => if w.distTo entry (w.inlegSite h) + 1 == m then 1 else 0
    | [] => 0''')],
    'two_to_the_u': [('* 3 ^ (w.unpassed entry)', '* 2 ^ (w.unpassed entry)')],
    'no_strike': [('def firstPower (w : Network) (entry : Nat) : Nat := (w.measure - w.strike) * 3', 'def firstPower (w : Network) (entry : Nat) : Nat := w.measure * 3')],
    'strike_at_every_dock': [('(w.measuredDocks.map (fun i => let l', '(((List.range w.size).filter w.isDock).map (fun i => let l')],
    'measure_d_plus_d': [('(w.links.map (fun l => w.dim l.1 * w.dim l.2))', '(w.links.map (fun l => w.dim l.1 + w.dim l.2))')],
    'closure_at_one_light_dock': [("w.lightDocks.any (fun d => w.lightDocks.any (fun d' => d != d' && w.joined d d'))",
                                   '!w.lightDocks.isEmpty')],
    'boosts_of_one_sign': [('def twoK (k : Nat) : Mat GI := Mat.kronG sZ', 'def twoK (k : Nat) : Mat GI := Mat.kronG I2')],
    'conjugate_far_end': [('def onPair (X : Mat GI) : Mat GI := Mat.subG (Mat.kronG X I2) (Mat.kronG I2 (transposeM X))',
                           'def onPair (X : Mat GI) : Mat GI := Mat.addG (Mat.kronG X I2) (Mat.kronG I2 (X.map (·.map conjG)))')],
    'bra_end_as_ket': [('def atBra (X : Mat GI) : Mat GI := Mat.scaleG (GI.neg GI.one) (adjointM X)',
                        'def atBra (X : Mat GI) : Mat GI := X')],
    'bra_dock_as_bra_end': [('def atBra (X : Mat GI) : Mat GI := Mat.scaleG (GI.neg GI.one) (adjointM X)',
                             'def atBra (X : Mat GI) : Mat GI := Mat.scaleG (GI.neg GI.one) (transposeM X)')],
    'pairs_unlinked': [('      | .pair j => if i < j then ⟨w.dims, w.links ++ [(4 + i, 4 + j)]⟩ else w',
                        '      | .pair _ => w')],
    'passage_fixes_any_first_hub': [("    | [h] => if arrivals.any (fun st => st.2 == h && w.dim (other (w.link st.1) h) == 3) then 1 else 0",
                                     "    | [_] => 1")],
    'doublets_at_every_dock': [(' && !measurable (w.genre (w.link (w.dockLink i))))', ')')],
    'leaf_at_the_ququart': [('      | .leaf => ⟨w.dims ++ [2], w.links ++ [(4 + i, w.size)]⟩',
                             '      | .leaf => ⟨w.dims ++ [2], w.links ++ [(3, w.size)]⟩')],
}

L = os.environ.get('LEAN', 'lean')
tmp = pathlib.Path(tempfile.mkdtemp())
for name in sys.argv[1:] or list(M):
    s = base
    for old, new in M[name]:
        assert s.count(old) == 1, (name, old)
        s = s.replace(old, new)
    text = s + tail
    f = tmp / (name + '.lean')
    f.write_text(text)
    out = subprocess.run([L, str(f)], capture_output=True, text=True, timeout=900)
    out = out.stdout + out.stderr
    lines = text.split('\n')
    lm = next(i for i, l in enumerate(lines) if l.startswith('theorem mainT')) + 1
    errs = [int(m.group(1)) for m in re.finditer(r':(\d+):\d+: error', out)]
    if any(e < lm for e in errs):
        print(f'{name:28s} the perturbed definitions do not compile')
        continue
    ol = out.split('\n')
    i = next((k for k, l in enumerate(ol) if l.startswith('([')), None)
    ev = '?' if i is None else ' '.join(l.strip() for l in ol[i:] if l.strip() and 'error' not in l)
    print(f"{name:28s} main {'proved' if not errs else 'FAILS '}  {ev}")
