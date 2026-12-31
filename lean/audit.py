#!/usr/bin/env python3
"""Audit the library against the rules that its README states.

(1) Outside comments there is no sorry, no axiom declaration, and no native, unsafe, or opaque code, in any module.
(2) What the paper calls an output is one: the numbers listed below occur, outside comments, in the statements and proofs of
    theorems alone, in every module of the namespace that computes them.
(3) module_order.txt names every module, each after the modules that it imports, and the top module imports them all.
(4) The two generated lists, module_map.tsv and ChainTheory/Report.lean, agree with the sources (make_lists.py --check).
(5) If axioms_report.txt is there, it holds one line for each theorem and names no axiom but Lean's three.

  python3 audit.py [folder]      exit status 0 when the audit passes
"""
import pathlib, re, subprocess, sys

ROOT = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else __file__).resolve()
if ROOT.is_file(): ROOT = ROOT.parent
problems = []

OUTPUTS = {   # namespace: the numbers that only its theorems may hold
    "Coupling": ["79", "48", "42", "31104", "169", "172", "319", "2871", "46656", "36", "11", "16"],
    "Leptons": ["67", "963", "3969", "79", "117", "155"],
    "Census": ["67", "107", "147", "27", "40"],
    "WhichParticles": ["67", "963", "3969", "85", "1125", "4455", "27", "40", "36"],
    "Values": ["137035999189565", "137035999189575", "1370359991770", "18361526734365", "18361526734375", "18361526734260",
               "1836152673426", "2067682827", "24621965", "51099895069", "10000183", "10000185", "99912", "99913", "10059",
               "10060", "10062", "10063", "10056", "10057", "105", "147", "96", "128"],
    "Muon": ["67", "963", "136.0787", "1360787", "1360788", "2322819463982327132330302606", "6985517257223955309979812176"],
    "Quarks": ["79", "172", "243", "2915", "2912", "19802", "19804", "54036", "54038", "11784", "11785", "4557", "4558",
               "44122779", "44122778", "873760926", "873760927", "47215161852", "47215161853", "20107188", "20107187",
               "10296489926", "10296489927", "2805093341764", "2805093341765"],
    "Neutrinos": ["81", "648", "729", "682", "9768", "57", "690"],
    "Inputs": ["67", "963", "3969", "81", "1296", "31104", "65536"],
    "Leaves": ["[-6, -3, -3, 0, 6]", "[0, 3, -3, 0, 6]", "[-2, -3, 1, 2, 0]", "[4, 3, 1, 2, 0]", "(0, 1, 0)", "125"],
    "Swap": ["19", "29", "211"],
    "QM": ["[[2, 3, 4], [3, 4], [4]]"],
    "Ledger": ["3200", "1164", "116438", "116439", "964", "800", "26993", "22981", "2318", "2383", "2006"],
    "Lines": ["48", "64"],
    "Nets": ["2912", "2915", "46592", "46640"],
    "Price": ["2912", "2915", "64", "46640", "46592", "46637"],
    "Measurements": ["35", "36", "169", "73", "96", "79"],
    "Steps": ["44"],
    "Fusion": ["[[2, 2]]", "[6, 6, 6]", "[1, 4, 4]", "120"],
    "Cosmology": ["12", "24", "36", "67", "108", "1260", "4489", "31104", "26873856", "2840138", "2840139", "407534", "407535",
                  "9822", "9823"],
    "Gravity": ["35", "102035892", "102035893", "6674338", "6674340", "6674300", "6673628", "6673629", "175175", "175185"],
    "Found": ["46640", "46592"],
    "Rivals": ["1840", "1924", "1808", "975", "1352", "365", "685", "3289", "2056", "1998", "228", "274", "2066", "255", "408",
               "2295", "178", "2806", "197", "144", "963", "67"],
}
GENERATED = {"LedgerRows"}   # the rows as printed, written by make_ledger.py: data, and so exempt from (2)

def code_of(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    return re.sub(r"^set_option [^\n]* in\n", "", text, flags=re.M)

order = (ROOT / "module_order.txt").read_text().split()
if not order: sys.exit("module_order.txt is empty: nothing would be audited")
present = {p.stem for p in (ROOT / "ChainTheory").glob("*.lean")} - {"Report", "Needs"}
if present != set(order): problems.append(f"module_order.txt and the modules differ: {sorted(present ^ set(order))}")

sources = {m: (ROOT / "ChainTheory" / (m + ".lean")).read_text(encoding="utf-8") for m in order if m in present}
top = (ROOT / "ChainTheory.lean").read_text(encoding="utf-8")
sources["(top)"] = top
for m, text in sources.items():
    imports = re.findall(r"^import (\S+)", text, flags=re.M)
    for i in imports:
        if not i.startswith("ChainTheory."): problems.append(f"{m} imports {i}, which is not one of the library's modules")
        elif m != "(top)" and order.index(i[12:]) >= order.index(m): problems.append(f"{m} stands before {i[12:]}, which it imports")
    if m == "(top)" and sorted(imports) != sorted("ChainTheory." + o for o in order): problems.append("the top module does not import every module once")
    if m != "(top)" and not re.match(r"(?:import [^\n]*\n)*\n*/- ChainTheory\.%s: [^\n]*\n   [^\n]*-/\n" % m, text):
        problems.append(f"{m} has no header of two lines")
    code = code_of(text)
    for pattern, what in [(r"\bsorry\b", "sorry"), (r"\badmit\b", "admit"), (r"^\s*(?:private |protected )?axiom\s", "axiom declaration"),
                          (r"native_decide", "native_decide"), (r"implemented_by", "implemented_by"), (r"@\[extern", "extern"),
                          (r"\bunsafe\b", "unsafe"), (r"\bopaque\b", "opaque"), (r"debug\.", "a debug option"),
                          (r"\brun_cmd\b|\belab\b|\bmacro_rules\b|\bsyntax\b", "a command or new syntax")]:
        if re.search(pattern, code, flags=re.M): problems.append(f"{m}: forbidden construct: {what}")
    if m in GENERATED: continue
    for ns, numbers in OUTPUTS.items():
        for start in re.finditer(r"^namespace (?:ChainTheory\.)?%s$" % ns, code, flags=re.M):
            a = start.start(); b = code.index("\nend " + ns, a)
            for d in re.split(r"\n(?=(?:theorem|def|abbrev|structure|inductive|instance|example|private def|omit|section|@\[)\b)", code[a:b]):
                if re.match(r"\s*(?:omit [^\n]* in\n)?\s*theorem", d): continue
                for n in numbers:
                    if re.search(r"(?<![\d.])" + re.escape(n) + r"(?![\d])", d):
                        problems.append(f"{m} ({ns}): {n} outside a theorem: {d.strip()[:60]!r}")

r = subprocess.run([sys.executable, str(ROOT / "make_lists.py"), "--check"], capture_output=True, text=True)
if r.returncode: problems.append(r.stdout.strip() or r.stderr.strip())

report = ROOT / "axioms_report.txt"
if report.exists():
    names = re.findall(r"^#print axioms (\S+)", (ROOT / "ChainTheory" / "Report.lean").read_text(), flags=re.M)
    text = re.sub(r"\n (?=\s)|,\n", lambda m: ", " if m[0].startswith(",") else " ", report.read_text(encoding="utf-8"))
    said = dict(re.findall(r"'([^']+(?:'[^']*)?)' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)", report.read_text(encoding="utf-8"), flags=re.S))
    missing = [n for n in names if n not in said]
    if missing: problems.append(f"the axiom report lacks {len(missing)} theorems, {missing[:3]}")
    for n, s in said.items():
        extra = set(re.findall(r"[\w.]+", s.split("[", 1)[1])) - {"propext", "Classical.choice", "Quot.sound"} if "[" in s else set()
        if extra: problems.append(f"{n} depends on {sorted(extra)}")
    if "sorryAx" in report.read_text(encoding="utf-8"): problems.append("sorryAx in the axiom report")

print("\n".join(problems) if problems else f"audit passed: {len(order) + 1} modules")
sys.exit(1 if problems else 0)
