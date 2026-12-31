#!/usr/bin/env python3
"""Keep the list of the paper's numbered statements, statements.tsv, and the table that README.md makes of it.

  python3 statements.py                 check that every theorem named there exists, count, and rewrite the table in README.md
  python3 statements.py --aux FILE.aux  first take the statements' numbers anew from the paper's LaTeX .aux file
  python3 statements.py --check         write nothing; exit status 1 if README.md or a name is out of date

Columns of statements.tsv: the label in the paper's source, kind, number, title, what Lean does (whole, part, or none), the theorems,
what they cover or leave out, and whether a script or an exact small case of the paper tests the statement. Standard library only.
"""
import collections, pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
START, END = "<!-- statements: written by statements.py -->", "<!-- end of statements -->"

def main(args):
    head, *lines = (HERE / "statements.tsv").read_text(encoding="utf-8").rstrip("\n").split("\n")
    rows = [l.split("\t") for l in lines]
    if args[:1] == ["--aux"]:
        numbers = dict(re.findall(r"\\newlabel\{([^}]*)\}\{\{([^}]*)\}", pathlib.Path(args[1]).read_text(encoding="utf-8", errors="replace")))
        lost = [r[0] for r in rows if r[0] not in numbers]
        if lost: sys.exit("not in the .aux file: " + ", ".join(lost))
        for r in rows: r[2] = numbers[r[0]]
        (HERE / "statements.tsv").write_text("\n".join([head] + ["\t".join(r) for r in rows]) + "\n", encoding="utf-8")
    declared = {l.split("\t")[0] for l in (HERE / "module_map.tsv").read_text(encoding="utf-8").split("\n")[1:]}
    unknown = [(r[0], t) for r in rows for t in r[5].split(", ") if t and "ChainTheory." + t not in declared]
    if unknown: print("no such theorem:", unknown); return 1
    count = collections.Counter(r[4] if r[4] != "none" else "script" if r[7] == "yes" else "neither" for r in rows)
    text = [START, "",
            f"The paper and its Supplement state {len(rows)} theorems, propositions, lemmas, and corollaries. Lean proves {count['whole']} whole and parts of "
            f"{count['part']}. Of the others, {count['script']} are tested by a script or on small exact cases of the paper, and "
            f"{count['neither']} by neither.", "",
            "| statement | Lean | theorems, in `ChainTheory` | what they cover or leave out |", "|---|---|---|---|"]
    for r in rows:
        if r[4] == "none": continue
        title = r[3].replace("$", "")
        text.append(f"| {r[1].capitalize()} {r[2]}, {title} | {r[4]} | {', '.join('`' + t + '`' for t in r[5].split(', '))} | {r[6]} |")
    text += ["", "The rest, with what Lean has near them:", ""]
    for r in rows:
        if r[4] == "none" and r[6]: text.append(f"- {r[1].capitalize()} {r[2]}, {r[3].replace('$', '')}: {r[6]}.")
    text += ["", "No theorem belongs to: " + "; ".join(f"{r[1].capitalize()} {r[2]}, {r[3].replace('$', '')}" for r in rows if r[4] == "none" and not r[6]) + ".",
             "", END]
    readme = (HERE / "README.md").read_text(encoding="utf-8")
    a, b = readme.index(START), readme.index(END) + len(END)
    new = readme[:a] + "\n".join(text) + readme[b:]
    if args[:1] == ["--check"]:
        print("README.md agrees with statements.tsv" if new == readme else "README.md is out of date"); return 0 if new == readme else 1
    (HERE / "README.md").write_text(new, encoding="utf-8")
    print(f"{len(rows)} statements: whole {count['whole']}, part {count['part']}, a script {count['script']}, neither {count['neither']}"); return 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
