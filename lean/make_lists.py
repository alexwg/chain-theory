#!/usr/bin/env python3
"""Write two lists from the sources: module_map.tsv, the module of every declaration, and ChainTheory/Report.lean, which prints
the axioms of every theorem.

  python3 make_lists.py            write both
  python3 make_lists.py --check    compare them with the files that are there, and write nothing

It reads ChainTheory.lean and ChainTheory/*.lean in the order of module_order.txt. Standard library only.
"""
import pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
KINDS = "theorem|def|abbrev|structure|inductive"

def without_comments(s):
    return re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", lambda m: "\n" * m[0].count("\n"), s, flags=re.S))

def declarations(text):
    """(kind, full name) of each declaration, by the namespaces that are open."""
    stack, out = [], []
    for line in without_comments(text).split("\n"):
        m = re.match(r"namespace ([\w.]+)", line)
        if m: stack.append(("namespace", m[1])); continue
        m = re.match(r"section\b *([\w.]*)", line)
        if m: stack.append(("section", m[1])); continue
        if re.match(r"end\b", line) and stack: stack.pop(); continue
        m = re.match(r"(?:@\[[^\]]*\] *)?(?:private |protected )?(%s) ([^\s:({\[]+)" % KINDS, line)
        if m:
            name = m[2]
            full = name[len("_root_."):] if name.startswith("_root_.") else ".".join([n for k, n in stack if k == "namespace"] + [name])
            out.append((m[1], full))
    return out

def main():
    order = (HERE / "module_order.txt").read_text().split()
    rows, theorems = ["declaration\tmodule"], []
    for m in order + [""]:
        path = HERE / "ChainTheory" / (m + ".lean") if m else HERE / "ChainTheory.lean"
        module = "ChainTheory" + ("." + m if m else "")
        for kind, name in declarations(path.read_text(encoding="utf-8")):
            rows.append(f"{name}\t{module}")
            if kind == "theorem": theorems.append(name)
    names = [r.split("\t")[0] for r in rows[1:]]
    twice = sorted({n for n in names if names.count(n) > 1})
    if twice: sys.exit("declared twice: " + ", ".join(twice))
    report = ("import ChainTheory\n\n/- ChainTheory.Report: the axioms of every theorem. Written by make_lists.py; do not edit by hand.\n"
              "   lake env lean ChainTheory/Report.lean > axioms_report.txt, after the build. -/\n\n"
              + "\n".join("#print axioms " + t for t in ["ChainTheory.main"] + [t for t in theorems if t != "ChainTheory.main"]) + "\n")
    files = {HERE / "module_map.tsv": "\n".join(rows) + "\n", HERE / "ChainTheory" / "Report.lean": report}
    if sys.argv[1:] == ["--check"]:
        bad = [p.name for p, t in files.items() if not p.exists() or p.read_text(encoding="utf-8") != t]
        print("both lists agree with the sources" if not bad else "out of date: " + ", ".join(bad)); return 1 if bad else 0
    for p, t in files.items(): p.write_text(t, encoding="utf-8")
    print(f"{len(rows) - 1} declarations, {len(theorems)} theorems, {len(order) + 1} modules"); return 0

if __name__ == "__main__":
    sys.exit(main())
