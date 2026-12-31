#!/usr/bin/env python3
"""Mutation tests of Parts F, K, O, R, S, T, and U: change one number, sign, or clause of a definition or a statement, and Lean must
refuse the module.

  LEAN=$(which lean) python3 mutations_lemmas.py [word ...]    all cases, or those whose module or description holds a word

It needs the library built: the compiled modules are looked for in LEAN_PATH, or else in .lake/build/lib/lean. A case that names
two modules, A+B, checks them as one file, so that a change in A meets the theorems of B. One Lean process at a time, a second to
two minutes a case, each with the error that refuses it. Exit status 0 when every change is refused.
"""
import os, pathlib, re, subprocess, sys, tempfile, time

HERE = pathlib.Path(__file__).resolve().parent
LEAN = os.environ.get("LEAN", "lean")
ENV = dict(os.environ, LEAN_PATH=os.environ.get("LEAN_PATH") or str(HERE / ".lake" / "build" / "lib" / "lean"))
CASES = [  # module, text (it occurs once), its replacement, what is changed
("Weights","2 ^ (a + b) * (a ^ a * b ^ b) = (a + b) ^ (a + b) ↔ a = b","2 ^ (a + b) * (a ^ a * b ^ b) = (a + b) ^ (a + b) ↔ a = 2 * b","one pair more: a third and two thirds"),
("Weights","(comes : ∀ n, ∃ u, u < 2 ^ n ∧ ¬ fixes a b n (others n u)) : b ≤ a","(comes : ∀ n, ∃ u, u < 2 ^ n ∧ ¬ fixes a b n (others n u)) : b < a","only a sure measurement: more than sure"),
("Weights","= V0 * (num j - recordedCount j recorded)","= V0 * (num j + recordedCount j recorded)","share-out: the energy grows with what is recorded"),
("Weights","(if g = t f then y else 0))) = x + y","(if g = t f then y else 0))) = x - y","finds: the sign of the exchange"),
("Rules","-- the rule asked twice of the operator E_01","clear twice","all or none without `asked twice`"),
("Nets","46640 * 2912 = 46592 * 2915","46640 * 2911 = 46592 * 2915","the price of an off-diagonal entry"),
("Nets","(t = ququart ∨ ∃ k, t = join (qutrit k) (qutrit (!k)))","(t = ququart ∨ ∃ k, t = join (qutrit k) (qutrit k))","where a row ends: two qutrits of like orientations"),
("Nets","2 * 11 * w + 2 * (w * L)","2 * 10 * w + 2 * (w * L)","directions: 10/3 for 11/3"),
("Qubits","if (a = 0) = (i = 0) then Mat.kronG","if (a = 0) = (i = 1) then Mat.kronG","either end of a W: the signs"),
("Qubits","(all : total (Ks.map fun k => k.2 * k.1) = 1)","(all : total (Ks.map fun k => k.1 * k.2) = 1)","outside: K K* for K* K"),
("Frames","(hd : 0 ≤ 1 - x - y - z + 2 * r)","(hd : 0 ≤ 1 - x - y - z + 3 * r)","lined-up: another determinant"),
("Frames","= 2 - (dotp ab b * dotp bb c * dotp cb a","= 2 + (dotp ab b * dotp bb c * dotp cb a","lined-up: the trace's sign"),
("Steps","Cyc.add (Cyc.ofInt 3) (Cyc.mul (Cyc.ofInt 3) (Cyc.root 3 e))","Cyc.add (Cyc.ofInt 3) (Cyc.mul (Cyc.ofInt 3) (Cyc.root 3 (2 * e % 3)))","two operators: the sense of the step"),
("Steps","2 * f = c * (k + k2)","2 * f = c * (k - k2)","the scheme's constant"),
("Sites","s6 (fun k => plane (f k) (fc k) a b) = 4 *","s6 (fun k => plane (f k) (fc k) a b) = 3 *","six planes add to three"),
("Sites","= tr A * tr B - tr (mul A B) := by","= tr A * tr B + tr (mul A B) := by","two ends of a qutrit: the sign"),
("Lines","on3 A B (mul Bd Ad) = 3 + 3 * l'","on3 A B (mul Bd Ad) = 3 + 3 * l","three operators: l for l*"),
("Lines","eight w f g = - pair f g","eight w f g = - 4 * pair f g","one way: the mean without a turn"),
("Steps","os.length == 44","os.length == 48","one core: the number of orientations"),
("Steps","= 3 * (s3 fun p => a p * a' p) * (s3 fun q => b q * b' q)","= 9 * (s3 fun p => a p * a' p) * (s3 fun q => b q * b' q)","a cut that nothing records: its weight"),
("Price","entryUnit objectWorld objectTwoPoint = 36 * 36 * 36 - 64","entryUnit objectWorld objectTwoPoint = 36 * 36 * 36 - 48","an entry's unit"),
("Questions","Color.invariants [1, 1] = 0","Color.invariants [1, 1] = 1","two like ends of a qutrit"),
("Passings","(h : num k * (a * a) = 1)","(h : num k * (a * a) = 2)","passings: ways that do not add up to one"),
("Passings","(sum k fun _ => a * 1) * (sum k fun _ => a * 1) = num k","(sum k fun _ => a * 1) * (sum k fun _ => a * 1) = 1","passings: once is never"),
("Pairs","if j = j' ∧ x = x' then num n else 0 := by\n  have swap","if j = j' ∧ x = x' then num m else 0 := by\n  have swap","swaps find pairs: the wrong number of phases"),
("Pairs","∀ j x, ∃ s0, ∀ s, shift s j = x ↔ s = s0","∀ j x, ∃ s0, ∀ s, shift s j = x → s = s0","swaps find pairs: a level that no shift reaches"),
("Measurements","brings (letters way1 ++ letters way1') = 7","brings (letters way1 ++ letters way1') = 8","the measurement of a body: two ways round the core"),
("Measurements","A ++ B ++ A.flatMap fun x => B.map fun y => even x y","A ++ B","the measurement of a body: no products between the measurements"),
("Measurements","def lightLetter (d1 d2 : Nat) : Int := (d2 : Int) - d1","def lightLetter (d1 d2 : Nat) : Int := (d2 : Int) + d1","whole clouds: light on a tick"),
("Measurements","(n : ends.count true = ends.count false)","(n : ends.count true = ends.count false + 1)","a long wave: a whole with a charge"),
("Measurements","def notBack (n M : Nat) : Nat := (n - 1) ^ M","def notBack (n M : Nat) : Nat := n ^ M","light from dock to dock: a Markov chain that never comes back"),
("Census","def share (d : Nat) : Nat := 2 * (d - 1)","def share (d : Nat) : Nat := 2 * d","the split of a link"),
("WhichParticles","2 * n + 2 * h + e) (l : links + 1 = n + loops) :\n    (loops","2 * n + h + e) (l : links + 1 = n + loops) :\n    (loops","which particles: a hub of three slots"),
("WhichParticles","= 2 * hubs.length + s) (q","= 2 * hubs.length + s + 1) (q","which particles: one loop more than the hubs' and the string's"),
("WhichParticles","extra rest ≤ corners.length)","extra rest ≤ corners.length + 1)","which particles: more on the ring than there are open ends"),
("WhichParticles","(slots : 2 * links + 2 = l.foldr","(slots : 2 * links + 1 = l.foldr","which particles: one open end in place of two"),
("WhichParticles","(c * c + s * s) + s * s := by\n  constructor","c * c + s * s := by\n  constructor","which particles: a uniform end on two planes"),
("WhichParticles","↔ g = B3 + L)","↔ g = B3 - L)","which particles: the other orientation of the singlet dock"),
("Bounds","chains.length ≤ B * L\n  | 0","chains.length ≤ B * L - 1\n  | 0","a bounded region: one row fewer"),
("Bounds","↔ n % 2 = 1 := by\n  have h","↔ n % 2 = 0 := by\n  have h","insertions: an even number"),
("Means","overlap F P * overlap F P ≤ overlap P (act Q P)) ∧","overlap F P ≤ overlap P (act Q P)) ∧","the root of the mean: the mean itself"),
("Quarks","    (Price.entryUnit Coupling.objectWorld Coupling.objectTwoPoint : Nat))","    (Coupling.chargedUnit Coupling.objectWorld Coupling.objectTwoPoint : Nat))","the quarks: an entry without its price"),
("Quarks","[1, 1, 3], [1, 1, 1], 3, offSinglet⟩","[1, 1, 3], [1, 1, 1], 1, offSinglet⟩","the quarks: one order in place of two"),
("Muon","def exponentLo (x d : Nat) : Nat := 3 * x * grid / (8 * (grid - d))","def exponentLo (x d : Nat) : Nat := 3 * x * grid / (8 * grid)","the muon: light that nothing screens"),
("Muon","def muon : Nat := Leptons.networkM.firstPower 11","def muon : Nat := Leptons.networkM.firstPower 11 + 1","the muon: one way more"),
("Gravity","def folds : Nat := Measurements.dockStates - 1","def folds : Nat := Measurements.dockStates","G: all 36 states in place of the 35 others"),
("Gravity","grid * (q ^ 3 - p ^ 3) ^ 2 / (q ^ 5 * p)","grid * (q ^ 3 - p ^ 3) / (q ^ 2 * p)","G: one measurement that can be shut in place of two"),
("Gravity","def hc : Nat := 662607015 * 299792458","def hc : Nat := 662607015 * 299729458","G: two digits of the speed of light exchanged"),
("Rivals","a / 2 == b / 2 | _ => false\n/-- A commutator","a % 2 == b % 2 | _ => false\n/-- A commutator","rivals: the wrong pairs of slots"),
("Rivals","links p.1 * c ^ open' p.1 p.2","links p.1 * c * open' p.1 p.2","rivals: hubs that add"),
("LedgerRows+Ledger","⟨2, 5, 232, 5, 232⟩,","⟨2, 4, 200, 5, 232⟩,","the ledger: the price of the third input"),
("LedgerRows+Ledger","   980,","   981,","the ledger: one digit of the reference"),
("Ledger","(100 * (2 * 23 - 1)) ≤ 2 ^ (2 * sum referenceSubtotals)","(100 * (2 * 24 - 1)) ≤ 2 ^ (2 * sum referenceSubtotals)","the ledger: about 24 times"),
("Ledger","Prints (answersOf steps) 1164 := by decide","Prints (answersOf steps) 1165 := by decide","the ledger: the last digit of the total"),
("Inputs","(i : Input.place c) (s1 : Step.weakPair c)","(i : True) (s1 : Step.weakPair c)","Part R: the weak angle without its input"),
("Inputs","(i1 : Input.light h.sought) (i2 : Input.whole h.start) (s1","(i1 : True) (i2 : Input.whole h.start) (s1","Part R: the last horizon without its input"),
("Inputs","def order {K : Type} [Field K] (o : TwoOrders K) : Prop := o.second = o.step * o.first ∧ o.entry = o.first + o.second","def order {K : Type} [Field K] (o : TwoOrders K) : Prop := o.second = o.first ∧ o.entry = o.first + o.second","Part R: two orders that do not turn"),
]

def merged(name):
    """The text of one module, or of two as one file."""
    imports, bodies, parts = [], [], name.split("+")
    for m in parts:
        t = (HERE / "ChainTheory" / (m + ".lean")).read_text(encoding="utf-8")
        imports += [l for l in re.findall(r"^import [^\n]*$", t, flags=re.M) if l[len("import ChainTheory."):] not in parts]
        bodies.append(re.sub(r"^import [^\n]*\n", "", t, flags=re.M))
    return "\n".join(dict.fromkeys(imports)) + "\n" + "\n".join(bodies)

# An error whose first line is of these kinds does not count as a refusal: a limit of Lean's was met, or the changed text is not Lean.
NOT_A_REFUSAL = re.compile(r"maximum recursion|timeout|heartbeats|memory|deep recursion|stack overflow|[Uu]nknown (identifier|constant)|unexpected|expected (token|command|term)")

def reason(out):
    """The first error that refuses the change, on one line; None if there is none."""
    errors = re.split(r"^\S*?:\d+:\d+: error(?:\([^)]*\))?: ", out, flags=re.M)[1:]
    errors = [e for e in errors if not NOT_A_REFUSAL.search(e.split("\n")[0])]
    return " ".join(re.split(r"^\S*?:\d+:\d+: ", errors[0], flags=re.M)[0].split()) if errors else None

def main(words):
    bad = tried = 0
    with tempfile.TemporaryDirectory() as d:
        path = pathlib.Path(d) / "Mutant.lean"
        for name, old, new, what in CASES:
            if words and not any(w in name or w in what for w in words): continue
            tried += 1; text = merged(name)
            if text.count(old) != 1:
                print(f"NOT ONCE ({text.count(old)})  {name}: {what}", flush=True); bad += 1; continue
            path.write_text(text.replace(old, new), encoding="utf-8"); t = time.time()
            r = subprocess.run([LEAN, "-j1", "-M", "3500", str(path)], capture_output=True, text=True, env=ENV)
            why = reason(r.stdout); refused = r.returncode != 0 and why is not None
            if re.search(r"object file|unknown module|unknown package", r.stdout): print("the library is not built:", r.stdout[:200]); return 2
            bad += not refused
            print(f"{'refused ' if refused else 'ACCEPTED'}  {name}: {what}  ({time.time() - t:.0f} s)  {(why or r.stdout.strip() or 'no error')[:90]}", flush=True)
    print(f"{tried - bad} of {tried} changes refused"); return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
