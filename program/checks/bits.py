#!/usr/bin/env python3
"""bits.py [FOLDER]: the inputs in bits, ours and those of the standard theories, and their ratio (the paper's Sec.
Inputs).

Ours are added up twice: from the clauses of the postulate (theory/inputs.py), and from the paper's table of every
step of the theory (tab:s-inputs), where a step that follows from others has the price zero. The standard theories are
added up from the paper's table of the same physics (tab:s-inputs-reference). A measured parameter x with the
uncertainty s costs log2(x/2s) bits, which is computed for each parameter in comparison/measured.py. FOLDER: the
folder of the paper's source (../paper by default).
"""
import re
import sys
from math import log2
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE))
from comparison import measured
from comparison.paper import macros
from theory.inputs import INPUTS, bits

# the rows of the standard theories' table that are single values of comparison/measured.py
PARAMETERS = {r'$1/\alpha$': 'alpha', r'$m_{H}$': 'm_H', r'$\alpha_{G}=Gm_{e}^{2}$': 'G', r'$v$': 'v',
              r'$\alpha_{s}(M_{Z})$ (reference side only)': 'alpha_s', r'$m_{\mu}/m_{e}$': 'm_mu',
              r'$m_{\tau}/m_{e}$': 'm_tau', r'$|V_{us}|$ (direct)': 'V_us', r'$|V_{cb}|$ (direct)': 'V_cb',
              r'$|V_{ub}|$ (direct)': 'V_ub'}


def rows(path, column, values):
    """[(name, bits)] of the rows of a table, from its column of bits."""
    out = []
    for line in path.read_text(encoding='utf8').split('\n'):
        cells = [c.strip() for c in re.sub(r'\\\\.*$', '', line).split(' & ')]
        if len(cells) != 4:
            continue
        text = re.sub(r'\\val([A-Za-z]+)(?:\{\})?', lambda m: values.get(m.group(1), '?'),
                      cells[column]).strip('$')
        if re.fullmatch(r'\d+(?:\.\d+)?', text):
            out.append((re.sub(r'\\(?:label|uses)\{[^}]*\}', '', cells[0]), float(text)))
    return out


def main(folder):
    values = macros(folder)
    ours = rows(folder/'figures'/'tab_s_inputs.tex', 2, values)
    theirs = rows(folder/'figures'/'tab_s_inputs_reference.tex', 3, values)
    print('CHAIN THEORY: the clauses of the postulate')
    for phrase, what, price in INPUTS:
        print('  %5.2f  %s: %s' % (price, phrase, what))
    print('  %5.2f  in all\nthe paper\'s table of every step: %d steps, %d with a price' % (
        bits(), len(ours), sum(b > 0 for _, b in ours)))
    for name, b in ours:
        if b:
            print('  %5.2f  %s' % (b, name))
    print('  %5.2f  in all' % sum(b for _, b in ours))
    print('THE STANDARD THEORIES: %d rows' % len(theirs))
    differing = 0
    for name, b in theirs:
        again, key = '', PARAMETERS.get(name)
        if key:
            x = measured.AVERAGE.get(key, measured.LATEST[key])
            y = log2(abs(x.value)/2/((x.up + x.down)/2))
            fits = abs(y - b) < 0.1  # uncertainties are published in one or two figures
            differing += not fits
            again = '   log2(x/2s) = %.2f%s' % (y, '' if fits else '  DIFFERS')
        print('  %6.2f  %s%s' % (b, name, again))
    total = sum(b for _, b in theirs)
    print('  %6.2f  in all\nRATIO %.2f' % (total, total/bits()))
    printed = [values.get(k) for k in ('CountIn', 'RefIn', 'CountFactorWord')]
    print('the paper prints %s, %s, and %s' % tuple(printed))
    right = [('%.2f' % bits(),), ('%.2f' % total,), ('%d' % (total/bits()), '%d' % round(total/bits(), -1))]
    differing += sum(a not in b for a, b in zip(printed, right)) + (abs(sum(b for _, b in ours) - bits()) > 0.006)
    print('AGREES' if not differing else 'DISAGREES in %d places' % differing)
    return 1 if differing else 0


if __name__ == '__main__':
    sys.exit(main(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parent/'paper'))
