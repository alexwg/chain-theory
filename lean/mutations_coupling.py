"""Perturb the definitions of ChainTheory.lean's Part A (the coupling) one at a time and re-check the main statement.

Runs Parts 0 and 1 of the file and the definitions of section A8 with each perturbation, the statement of the main
theorem, the parity part of `commutator_records`, A8's counts, and the held object's count under the site rule
(`held_count`), each by decide +kernel, and prints which are still proved and what the readout becomes.
Usage: LEAN=/path/to/lean python3 mutations_coupling.py [name ...]   (about two seconds per case)
"""
import subprocess, sys, os
import pathlib
HERE=pathlib.Path(__file__).resolve().parent
import re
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
src=part('Coupling').split('\n')
cut=next(i for i,l in enumerate(src) if l.startswith('/-! ## A1.9'))
base='\n'.join(src[:cut])
_t=ALL[ALL.index('/-! ## A8.'):]
_t=_t[:_t.index('\nend Coupling\n')]
import re as _re
_blocks=_re.split(r'\n(?=theorem |def |abbrev |/--|/-!)', _t)
_keep=[]
for _i,_b in enumerate(_blocks):
  if _b.startswith('theorem '): continue
  if _b.startswith('/--') and (_i+1>=len(_blocks) or _blocks[_i+1].startswith('theorem ')): continue
  _keep.append(_b)
NEWDEFS='\n'.join(_keep)
base=base+'\n'+NEWDEFS
tail='''
theorem mainT :
    TwoPoint.valid objectWorld objectTwoPoint = true ∧
    fixesFar (objectWorld.dim objectTwoPoint.center) (objectWorld.dim objectTwoPoint.measured1.2) = true ∧
    fixesFar (objectWorld.dim objectTwoPoint.measured1.2) (objectWorld.dim objectTwoPoint.center) = false ∧
    (records (measuredEnd (objectWorld.dim objectTwoPoint.center) (objectWorld.dim objectTwoPoint.measured1.2))
        (farEnd (objectWorld.dim objectTwoPoint.center) (objectWorld.dim objectTwoPoint.measured1.2))).all
      (fun f => neZ (parity f)) = true ∧
    readout objectWorld objectTwoPoint = ([(1, 79), (2, 48), (3, 42), (6, 3)], 31104) := by
  decide +kernel
theorem commT : (commutatorRecords 3 2).all (fun f => eqZ (parity f) (-1)) = true := by decide +kernel
theorem waysT : recordWays objectWorld objectTwoPoint = 319 := by decide +kernel
theorem nucT : stringOutcomes 3 * recordWays objectWorld objectTwoPoint = 2871 := by decide +kernel
theorem heldT : heldReadoutDim objectWorld objectTwoPoint = 36 * 36 * 36 := by decide +kernel
theorem countT : heldCount true false objectWorld objectTwoPoint = (10, 3) := by decide +kernel
#eval readout objectWorld objectTwoPoint
#eval (recordWays objectWorld objectTwoPoint, heldReadoutDim objectWorld objectTwoPoint)
end Coupling
end ChainTheory
'''
KX='  (if eqZ (sigX r) (-1) then x else 1) * (if eqZ (sigY t r) (-1) then wY w t r else 1)'
M={
 'BASE':[],
 'fixesFar_always_true':[('def fixesFar (dA dB : Nat) : Bool := rank ((List.range dA).map (steered dA dB)) == dB','def fixesFar (dA dB : Nat) : Bool := true')],
 'measured_at_qubit':[('def measuredEnd (dA dB : Nat) : Nat := if fixesFar dA dB then dA else dB','def measuredEnd (dA dB : Nat) : Nat := if fixesFar dA dB then dB else dA'),('def farEnd (dA dB : Nat) : Nat := if fixesFar dA dB then dB else dA','def farEnd (dA dB : Nat) : Nat := if fixesFar dA dB then dA else dB')],
 'X_at_far_end':[('def wX (dA dB : Nat) : Nat := measuredEnd dA dB','def wX (dA dB : Nat) : Nat := farEnd dA dB')],
 'X_where_letters_sit':[(KX,"  (if eqZ (sigX r) (-1) then (if (letterSlots (r.form.headD (0, [])).2).all (fun s => slotEnd s == 1) then 2 else x) else 1) * (if eqZ (sigY t r) (-1) then wY w t r else 1)")],
 'Y_at_center':[('    | s :: _ => w.dim (slotQudit t s)','    | _ :: _ => w.dim t.center')],
 'X_Y_factors_swapped':[(KX,"  (if eqZ (sigX r) (-1) then 2 else 1) * (if eqZ (sigY t r) (-1) then x else 1)")],
 'moved_per_letter':[('  | (_, a) :: _ => !(sameSet ((occupies t a).map (linkExchange t)) (occupies t a))','  | (_, a) :: _ => (occupies t a).any (fun q => linkExchange t q != q)')],
 'copies_separate':[('  if slotEnd s = 0 then t.center else if s / 2 = 0 then t.measured1.2 else t.measured2.2','  if slotEnd s = 0 then 100 + s / 2 else if s / 2 = 0 then t.measured1.2 else t.measured2.2'),('  if q = t.measured1.2 then t.measured2.2 else if q = t.measured2.2 then t.measured1.2','  if q = 100 then 101 else if q = 101 then 100 else if q = t.measured1.2 then t.measured2.2 else if q = t.measured2.2 then t.measured1.2'),('  dim := fun q => if q = 0 then 3 else 2','  dim := fun q => if q = 0 ∨ 100 ≤ q then 3 else 2')],
 'survival_ignores_own_sign':[('  | some g => sameForm g (r.form.map (fun u => (r.sign * u.1, u.2)))','  | some g => sameForm g r.form')],
 'commutators_carry_no_measurements':[('some ⟨fg.1, orderSign dB, some fg.2⟩','some ⟨fg.1, orderSign dB, none⟩')],
 'register_full_unmeasured':[('  if whole then (d1 * d2) * (d1 * d2) else (d1 * d1 - 1) * (d2 * d2 - 1)','  if whole then (d1 * d2) * (d1 * d2) else (d1 * d2) * (d1 * d2)')],
 'register_whole_arm':[('  if whole then (d1 * d2) * (d1 * d2) else','  if whole then (d1 * d2) * (d1 * d2) + 1 else')],
 'no_commutator_records':[('  if weylIsSign dB then\n    let nb := (slotBasis dA dB 1).length','  if false then\n    let nb := (slotBasis dA dB 1).length')],
 'commutators_keep_sums':[('if eqZ (parity fg.1) (orderSign dB) then','if eqZ (parity fg.1) (-orderSign dB) then')],
 'commutators_keep_both':[('if eqZ (parity fg.1) (orderSign dB) then','if true then')],
 'exch_shift1':[('def exch (s : Nat) : Nat := (s + 2) % 4','def exch (s : Nat) : Nat := (s + 1) % 4')],
 'drop_fixed':[('  odd ++ even ++ fixedP ++ commutatorRecs dA dB','  odd ++ even ++ commutatorRecs dA dB')],
 'drop_even':[('  odd ++ even ++ fixedP ++ commutatorRecs dA dB','  odd ++ fixedP ++ commutatorRecs dA dB')],
 'born_weights':[('addRoot (kOf (wX dc df) w t r) acc','addRoot (kOf (wX dc df) w t r * kOf (wX dc df) w t r) acc')],
 'state_not_held':[('  registerDim w (fun l => l == t.measured1 || l == t.measured2 || l == t.state)','  registerDim w (fun l => l == t.measured1 || l == t.measured2)')],
 'string_outcomes_d':[('def stringOutcomes (d : Nat) : Nat := d * d','def stringOutcomes (d : Nat) : Nat := d')],
 'wX_dA_equiv':[('def wX (dA dB : Nat) : Nat := measuredEnd dA dB','def wX (dA dB : Nat) : Nat := dA')],
 'count_measurements_fix_nothing':[('gaugeAndCount perSite (heldNet w t) (measuredCopies w t ++ (if hubFixed','gaugeAndCount perSite (heldNet w t) ([] ++ (if hubFixed')],
 'count_hub_fixed':[('(if hubFixed then hubCopies w t else [])','hubCopies w t')],
 'count_frame_per_copy':[('(fun cp => (if perSite then cp.1.1 else cp.2, cp.1.2))','(fun cp => (cp.2, cp.1.2))')],
 'count_stored_rank_one':[('(List.range dD).map (fun j => pairKet hubDim dD i j))','(List.range dD).map (fun j => if i = 0 then pairKet hubDim dD i j else 0))')],
}
L=os.environ.get('LEAN','lean')
names=sys.argv[1:] or list(M)
import tempfile
tmp=pathlib.Path(tempfile.mkdtemp())
for name in names:
  s=base
  for o,n in M[name]:
    assert o in s,(name,o)
    s=s.replace(o,n,1)
  f=tmp/(name+'.lean'); f.write_text(s+tail)
  r=subprocess.run([L,str(f)],capture_output=True,text=True,timeout=900)
  out=r.stdout+r.stderr
  ev=[l for l in out.split('\n') if l.startswith('(')]
  lines=(s+tail).split('\n')
  names_=['mainT','commT','waysT','nucT','heldT','countT']
  starts=[next(i for i,l in enumerate(lines) if l.startswith('theorem '+n))+1 for n in names_]
  import re
  errs=[int(m.group(1)) for m in re.finditer(r':(\d+):\d+: error',out)]
  if any(e<starts[0] for e in errs):
    print(f"{name:34s} the perturbed definitions do not compile"); continue
  bounds=starts+[10**9]
  ok={n: not any(bounds[i]<=e<bounds[i+1] for e in errs) for i,n in enumerate(names_)}
  print(f"{name:34s} " + '  '.join(f"{n[:-1]} {'ok' if ok[n] else 'FAIL'}" for n in names_) + f"   {' '.join(ev[:2]) if ev else '?'}")
