#!/usr/bin/env python3
r"""Write ChainTheory/LedgerRows.lean, the rows of the paper's input tables, from the files that the tables are printed from.

  python3 make_ledger.py FIGURES            write the module
  python3 make_ledger.py FIGURES --check    compare it with the module that is there, and write nothing

FIGURES is the paper's folder figures/. The script reads there
  tab_s_inputs.tex              every step of the theory that has another answer, with its price and what it would cost as an assumption
  tab_assumptions.tex           the paper's table of inputs, with the price of each
  tab_s_inputs_reference.tex    the reference theories' rows and subtotals
A price is log2 of a number of answers. The script finds this number from the printed price, and Lean checks that its
logarithm rounds to the print. Nothing is added up here: the sums are theorems of ChainTheory/Ledger.lean.
Standard library only.
"""
import pathlib, re, sys
from decimal import Decimal

HERE = pathlib.Path(__file__).resolve().parent
TARGET = HERE / "ChainTheory" / "LedgerRows.lean"

def cents(x):
    """A printed number of bits, in hundredths."""
    v = Decimal(str(x)) * 100
    if v != v.to_integral_value(): sys.exit(f"{x} has more than two decimals")
    return int(v)

def rounds(n, k):
    """log2 n rounds to k hundredths: 2 k - 1 <= 200 log2 n < 2 k + 1."""
    return 2 ** (2 * k) <= 2 * n ** 200 and n ** 200 < 2 ** (2 * k + 1)

def answers(k):
    """The least whole number whose logarithm rounds to k hundredths."""
    n = max(1, int(2 ** (k / 100) * 0.99))
    while not rounds(n, k):
        n += 1
        if n > 2 ** (k / 100) * 1.01 + 2: sys.exit(f"{k / 100} is the logarithm of no whole number")
    return n

def plain(s):
    """A row's name without its TeX, for a comment."""
    s = re.sub(r"Sec\.~\\ref\{\w+:(\w+)\}", r"the section labeled \1", s)
    s = re.sub(r"\\ref\{\w+:(\w+)\}", r"(\1)", s)
    s = re.sub(r"\\bar\{([^{}]*)\}", r"\1-bar", s)
    for _ in range(2): s = re.sub(r"\\(?:mathrm|mathbb|overline|text)\{([^{}]*)\}", r"\1", s)
    s = re.sub(r"\\tfrac\{(\w+)\}\{(\w+)\}", r"\1/\2", s)
    return re.sub(r"\s+", " ", s.replace("$", "").replace("\\", " ").replace("~", " ").replace("{", "").replace("}", "")).strip()

def bits(cell):
    """The number in a cell of the table, or None for a dash."""
    m = re.fullmatch(r"\$(?:([0-9.]+)|(\\val\w+\{\}))\$", cell.strip())
    return (m[1] or m[2]) if m else None

def steps(fig):
    """The rows of the table of every step: (group, name, place, price, price as an assumption)."""
    t = (fig / "tab_s_inputs.tex").read_text(encoding="utf-8")
    group, rows = "", []
    for cell in t.split("\\\\"):
        h = re.search(r"\\multicolumn\{4\}\{[^\n]*\\textit\{(.*)\}\}\s*$", cell)
        if h: group = h[1]
        parts = cell.split(" & ")
        if len(parts) != 4 or bits(parts[2]) is None: continue
        name = re.sub(r"\\(?:label|uses)\{[^{}]*\}", "", parts[0])
        name = re.sub(r"^\*?\s*(?:\\noalign\{[^{}]*\})?\s*(?:\\(?:hline|lightrule|endhead|endfirsthead|endfoot|endlastfoot)\s*)*", "", name)
        rows.append((group, name, parts[1], bits(parts[2]), bits(parts[3])))
    return rows

def theory(fig):
    table = steps(fig)
    # the paper's inputs, in its order: a label may be one of two for the same input
    order, price = [], []
    files = [f for f in (fig.parent / "numbers.tex", fig.parent / "price.tex") if f.exists()]
    numbers = dict(re.findall(r"\\newcommand\{(\\val\w+)\}\{([0-9.]+)\}", "".join(f.read_text(encoding="utf-8") for f in files)))
    value = lambda x: numbers[x[:-2]] if x.startswith("\\") else x
    for line in (fig / "tab_assumptions.tex").read_text(encoding="utf-8").splitlines():
        m = re.match(r"\\asmp?\{(\w+)\}((?:\\label\{st:\w+\})*).*&\s*(?:\$([^$]*)\$)?\s*\\\\", line)
        if not m: continue
        names = [m[1]] + re.findall(r"st:(\w+)", m[2])
        if m[3] is None: continue            # the heading of an input in parts, which its parts price
        order.append(names); price.append(cents(value(m[3])))
    rows = []
    for group, name, place, p, q in table:
        k, q = cents(value(p)), cents(value(q)) if q else 0
        inp = len(order)
        if k:
            first = re.search(r"\\ref\{st:(\w+)\}", place)
            inp = next(i for i, names in enumerate(order) if first and first[1] in names)
        rows.append((group, plain(name), inp, answers(k), k, answers(q), q))
    return order, price, rows

def reference(fig):
    t = (fig / "tab_s_inputs_reference.tex").read_text(encoding="utf-8")
    blocks, subtotals = [], []
    for cell in t.split("\\\\"):
        cell = cell.strip()
        h = re.search(r"\\multicolumn\{4\}\{@\{\}l\}\{.*\\textit\{(.*)\}\}$", cell)
        if h: blocks.append((plain(h[1]), []))
        m = re.search(r"&\s*\$([0-9.]+)\$$", cell)
        if m and blocks:
            name = re.sub(r"^\*?\s*(?:\\lightrule\s*)?", "", cell).split(" & ")[0]
            blocks[-1][1].append((plain(re.sub(r"\\emph\{\(derived\)\}", "(derived)", name))[:90], cents(m[1])))
        s = re.search(r"\\multicolumn\{2\}\{r@\{\}\}\{\$([0-9.]+)\$\}$", cell)
        if s: subtotals.append(cents(s[1]))
    return blocks, subtotals

def module(fig):
    order, price, rows = theory(fig)
    blocks, subtotals = reference(fig)
    out = ["import ChainTheory.Algebra", "",
           "/- ChainTheory.LedgerRows: Part O, the rows of the input tables. Written by make_ledger.py; do not edit by hand.",
           "   Holds Sec. S41 (Inputs): Tables \"Every step\" and \"The same physics in the Standard Model\"; the sums are in Ledger. -/",
           "", "set_option autoImplicit false", "", "namespace ChainTheory", "namespace Ledger", "",
           "/-- A step of the theory: the input that pays for it, by its place in the paper's table of inputs (the last number",
           "stands for none), the number of its answers and its printed price, and the same two for the step as an assumption.",
           "A price is log2 of a number of answers, printed in hundredths of a bit. -/",
           "structure Step where", "  input : Nat", "  answers : Nat", "  price : Nat", "  rivals : Nat", "  refused : Nat", "",
           f"/-- The paper's table of inputs: its printed prices, in hundredths, for {', '.join(' = '.join(n) for n in order)}. -/",
           "def printedInputs : List Nat := " + "[" + ", ".join(map(str, price)) + "]", "",
           "/-- Every step that has a price, in the printed order. -/", "def steps : List Step := ["]
    group = None
    for i, (g, name, inp, n, k, m, q) in enumerate(rows):
        if g != group: out.append(f"  -- {plain(g)}"); group = g
        out.append(f"  ⟨{inp}, {n}, {k}, {m}, {q}⟩{',' if i + 1 < len(rows) else ''}  -- {name}")
    out += ["  ]", "", "/-- The reference theories: the printed bits of each row, in hundredths, by block. -/", "def referenceBlocks : List (List Nat) := ["]
    for i, (name, rs) in enumerate(blocks):
        out.append(f"  -- {name}")
        for l in range(0, len(rs), 1):
            out.append(("  [" if l == 0 else "   ") + str(rs[l][1]) + ("," if l + 1 < len(rs) else ("]" + ("," if i + 1 < len(blocks) else ""))) + f"  -- {rs[l][0]}")
    out += ["  ]", "", "/-- Their printed subtotals. -/", "def referenceSubtotals : List Nat := [" + ", ".join(map(str, subtotals)) + "]", "",
            "end Ledger", "end ChainTheory", ""]
    return "\n".join(out)

if __name__ == "__main__":
    if len(sys.argv) not in (2, 3) or (len(sys.argv) == 3 and sys.argv[2] != "--check"): sys.exit(__doc__)
    text = module(pathlib.Path(sys.argv[1]))
    if len(sys.argv) == 3:
        same = TARGET.exists() and TARGET.read_text(encoding="utf-8") == text
        print("LedgerRows.lean agrees with the tables" if same else "LedgerRows.lean does not agree with the tables")
        sys.exit(0 if same else 1)
    TARGET.write_text(text, encoding="utf-8")
    print("wrote", TARGET)
