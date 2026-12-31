#!/usr/bin/env python3
"""what_rests.py [FOLDER]: which of the thirty constants, G Lambda, and m_p/m_e rests on which other, compared with
the paper's table "What rests on what" (tab:values) and its figure of the uses (fig:uses). It takes four to five
minutes.

Every derivation hands its value to theory/register.py, and all others take what comes back, so values can be held.
1. DIRECT  Every constant is held at our own value, and one at a time is changed by a part in a thousand. A constant
           whose own derivation then changes takes the value of the one that was changed.
2. COUNTS  With every constant held, one shared count or input is changed at a time. A constant that changes has this
           count in its own derivation.
3. MOVES   One constant at a time is taken from its measurement, and nothing else is held. The result is the largest
           change of any other constant, in units of our error and that of the measurement together.
FOLDER: the folder of the paper's source (../paper by default).
"""
import re
import sys
import time
import warnings
from math import hypot, log
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE))
from comparison import measured
from comparison.compare import error_beside
from comparison.measured import GEV, PIVOT, T_NOW
from comparison.texlabels import with_numbers
from comparison.values import Ours
from test_no_measured_number import load
from theory import borrowed

CHANGED = 1.001
# in the order of the paper's table; those in one bracket share a row there
ROWS = (('alpha',), ('M_Z',), ('alpha_s',), ('theta_bar',), ('v',), ('m_H',), ('m_mu',), ('m_tau',), ('m_p',),
        ('m_s',), ('m_u/m_d', 'm_s/m_ud', 'm_c/m_s'), ('m_b/m_s',), ('m_t',), ('V_us', 'V_cb', 'V_ub', 'phi_3'),
        ('dm21', 'dm31'), ('s12', 's13', 's23', 'delta'), ('G',), ('Lambda',), ('omega_b',), ('omega_c',),
        ('A_s', 'n_s'), ('theta_MC',))
NAMES = [name for row in ROWS for name in row if name != 'theta_bar']  # theta-bar is zero and takes nothing
# values at the end of a derivation: no other one takes them from the register
ENDS = ('m_u/m_d', 'V_us', 'V_cb', 'V_ub', 'phi_3', 's12', 's13', 's23', 'delta', 'A_s', 'n_s', 'theta_MC')
HOLD = [name for name in NAMES if name not in ENDS]
# the smallest slope that counts as a use; closed formulas have no numerical noise
SMALLEST = dict(dict.fromkeys(NAMES, 1e-4), alpha=1e-6, m_p=1e-6, m_mu=1e-6, G=1e-6, Lambda=1e-6, m_tau=1e-5)


def replaced(*pairs):
    """an edit of the text of a module, in which every old piece must stand."""
    def edit(text):
        for old, new in pairs:
            assert old in text, old
            text = text.replace(old, new.replace('@', repr(CHANGED)))
        return text
    return edit


def behind(line, more):
    """an edit that adds to the end of a line."""
    return line, line + more


# name: (what is changed, {module: edit})
COUNTS = {
    '172': ("the junction's 172 records",
            dict(counts=replaced(behind('SUM_ROOTS = sum(n*sqrt(k) for n, k in RECORDS)', '*@'),
                                 behind('NUCLEON = QUTRIT**2*SUM_WAYS', '*@'),
                                 behind('KEPT, KEPT_OF = reversal_share()', '; KEPT *= @')))),
    '67': ("the electron's 67",
           dict(counts=replaced(('\nQUARK = ', '\nLEPTON[0] *= @\nQUARK = ')))),
    '36': ('the 36 ways of a measured link',
           dict(counts=replaced(behind('WHOLE_ARM = (QUTRIT*QUBIT)**2', '*@')),
                cosmology=replaced(('REGISTER**4//WHOLE_ARM**6', 'REGISTER**4/WHOLE_ARM**6')))),
    'step': ("the quarks' counts",
             dict(counts=replaced(('\nRECORDS = ',
                                   '\nQUARK = [n*@**k for k, n in enumerate(QUARK, 1)]\nRECORDS = ')))),
    'bit': ('a pair holds one bit',
            dict(gravity=replaced(('log(2)', '(log(2)*@)')),
                 running=replaced(('RESPONSE = 3/(16*log(2))', 'RESPONSE = 3/(16*log(2)*@)')),
                 cosmology=replaced(('4*log(2)', '4*log(2)*@')))),
    'sure': ('a sure outcome has the chance one',
             dict(gravity=replaced(('(MEASUREMENTS_FREE/ALPHA', '(@*MEASUREMENTS_FREE/ALPHA'),
                                   ('exp(2/ALPHA)', 'exp(2*@/ALPHA)')),
                  masses=replaced(('S = 1 - ALPHA', 'S = @ - ALPHA')),
                  cosmology=replaced(('sqrt(PLACES*pi/4)', 'sqrt(@*PLACES*pi/4)'),
                                     ('self.units = 4*pi*', 'self.units = @*4*pi*')))),
    'size': ('the response of a closed qubit',
             dict(running=replaced(behind('return 0.5 - WEAK_RESPONSE', '*@')))),
    'rings': ("the two orders of an up quark's step",
              dict(mixing=replaced(('ways_u = [color_ways(0), color_ways(1), ',
                                    'ways_u = [color_ways(0), color_ways(1)*@, '),
                                   ('phase = (PHASE_SENSE*pi/2, PHASE_SENSE*pi/6)',
                                    'phase = (PHASE_SENSE*pi/2*@, PHASE_SENSE*pi/6*@)')))),
    'closed': ('in a closed measurement, each way counts as one pair',
               dict(gravity=replaced(('LEPTON[0]**2*exp', '@*LEPTON[0]**2*exp')),
                    counts=replaced(behind('PLACES = QUQUART*(QUQUART - 1)', '*@')),
                    cosmology=replaced(('self.units = 4*pi*', 'self.units = 4*pi/@*')))),
    'end': ('the twelve placements of a relic',
            dict(counts=replaced(behind('PLACES = QUQUART*(QUQUART - 1)', '*@')))),
}


def run(held=None, edit=None, near=None, perturbations=None, place=None):
    """({name: the value of its own derivation}, in the units of the theory, while all others take what is held; the
    solution; the perturbations). place: the energy at which the quarks' masses are quoted."""
    T = load(edit=edit, held=held, place=place)
    s = T.solution.Solution(near=near)
    sky = T.cosmology.Sky(s)
    own, mu = dict(T.register.OWN), place or T.borrowed.TWO_GEV/s.flow()
    r, V, nu = s.quark_mass_ratios(mu), abs(s.V), s.nu
    own.update({'m_s': s.quark_mass('s', mu), 'm_u/m_d': r['ud'], 'm_s/m_ud': r['s_ud'], 'm_c/m_s': r['cs'],
                'm_b/m_s': r['bs'], 'V_us': V[0, 1], 'V_cb': V[1, 2], 'V_ub': V[0, 2],
                'phi_3': T.mixing.triangle(s.V)[2], 's12': nu['s12'], 's13': nu['s13'], 's23': nu['s23'],
                'delta': nu['delta'], 'theta_MC': sky.look(T_NOW)['theta']})
    perturbations = perturbations or T.cosmology.Perturbations().spectrum(PIVOT)
    own.update(A_s=perturbations['A'], n_s=perturbations['n'])
    return {name: float(own[name]) for name in NAMES}, s, perturbations


def cosmological():
    """G Lambda as measured."""
    x = measured.LAMBDA*(measured.HBARC*1e-2/GEV/measured.PLANCK_MASS)**2
    return measured.Measured(x, x*measured.LAMBDA_ERROR, x*measured.LAMBDA_ERROR, 'yes', 'omori2026', '')


def slopes(new, old):
    """d ln(value)/d ln(what was changed)."""
    return {k: log(abs(new[k]/old[k]))/log(CHANGED) for k in NAMES}


def table(first, uses, holds, moves):
    """[(row, the values that it takes, its marks, the last column)], by the rules in the caption of tab:values."""
    whole = {k: hypot(first['own'][k], first['error'][k]) for k in NAMES}
    closed = ('m_mu', 'm_tau', 'm_p', 'Lambda', 'G')  # for these, every value that they take is named
    out = []
    for row in ROWS:
        takes, counted = {}, set()
        for k in row:
            if k == 'theta_bar':
                continue
            for j, s in uses[k].items():
                size = abs(s)*max(abs(first['gap'][j]), first['error'][j]/abs(first['value'][j]))
                if j not in row and (k in closed or abs(s) > 0.2 or size*abs(first['value'][k])/whole[k] > 0.1):
                    takes[j] = max(takes.get(j, 0), abs(s))
            counted |= holds[k]
        most = max(((abs(d)/whole[k], abs(d)/hypot(whole[k], more), k) for j in row if j in moves
                    for k, (d, more) in moves[j].items() if k not in row), default=(0.0, 0.0, ''))
        out.append((row, sorted(takes, key=lambda j: -takes[j]), counted, most))
    return out


def main(folder):
    begin = time.time()
    warnings.filterwarnings('ignore', 'The occurrence')  # of roundoff, in one integral at the changed values
    ours = Ours()
    values, own = ours.values, ours.uncertainty()
    _, near, perturbations = run()
    place = borrowed.TWO_GEV/near.flow()
    base, near, _ = run(near=near, perturbations=perturbations, place=place)
    again, near, _ = run(near=near, perturbations=perturbations, place=place)
    first = dict(own=dict(own, Lambda=0.0), value=dict(values, Lambda=base['Lambda']), error={}, gap={})
    for k in NAMES:
        x = first['value'][k]
        entry = cosmological() if k == 'Lambda' else measured.LATEST[k]
        first['error'][k] = error_beside(entry, x, k)
        first['gap'][k] = entry.value/x - 1
    hold = {k: again[k] for k in HOLD}
    held, near_held, _ = run(held=hold, perturbations=perturbations, place=place)
    lag = max(abs(held[k]/again[k] - 1) for k in NAMES)
    print('With every constant held at our own value, each derivation gives its own value again, to %.0e.' % lag)
    uses = {k: {} for k in NAMES}
    for j in HOLD:
        new, _, _ = run(held=dict(hold, **{j: hold[j]*CHANGED}), near=near_held, perturbations=perturbations,
                        place=place)
        for k, s in slopes(new, held).items():
            if k != j and abs(s) > SMALLEST[k]:
                uses[k][j] = s
    print('\n1. THE VALUES THAT EACH CONSTANT TAKES, with d ln(its own)/d ln(the other)')
    for k in NAMES:
        print('  %-10s %s' % (k, ', '.join('%s %+.2g' % (j, s) for j, s in sorted(
            uses[k].items(), key=lambda x: -abs(x[1]))) or 'no other'))
    holds, sizes = {k: set() for k in NAMES}, {}
    for name, (what, edit) in COUNTS.items():
        new, _, _ = run(held=hold, edit=edit, near=near_held, place=place)
        sizes[name] = {k: s for k, s in slopes(new, held).items() if abs(s) > SMALLEST[k]}
        for k in sizes[name]:
            holds[k].add(name)
    print('\n2. THE CONSTANTS WITH EACH COUNT IN THEIR OWN DERIVATION, with d ln(value)/d ln(count)')
    for name, found in sizes.items():
        print('  %-7s %-46s %s' % (name, COUNTS[name][0], ', '.join('%s %+.2g' % x for x in found.items())))
    moves = {}
    for j in HOLD:
        gap, more = first['gap'][j], first['error'][j]/abs(first['value'][j])
        if j == 'alpha':  # what is compared is its inverse
            gap = 1/(1 + gap) - 1
        a, _, _ = run(held={j: again[j]*(1 + gap)}, near=near, perturbations=perturbations, place=place)
        b, _, _ = run(held={j: again[j]*(1 + gap + more)}, near=near, perturbations=perturbations, place=place)
        moves[j] = {k: ((a[k]/again[k] - 1)*first['value'][k], (b[k]/a[k] - 1)*first['value'][k])
                    for k in NAMES if k != j}
    lines = table(first, uses, holds, moves)
    print('\n3. THE TABLE, as in %s of the paper' % with_numbers('{tab:values}'))
    for row, takes, counted, (most, with_given, where) in lines:
        print('  %-34s takes %-52s counts %-26s moves others by %.2f%s' % (
            ', '.join(row), ', '.join(takes) or '-', ', '.join(c for c in COUNTS if c in counted) or '-', most,
            ' in %s (%.1f)' % (where, with_given) if most > 0.1 else ''))
    whole = {k: hypot(first['own'][k], first['error'][k]) for k in NAMES}
    thirty = [k for k in NAMES if k not in ('Lambda', 'm_p')] + ['theta_bar']
    quiet = sum(all(abs(d) < 0.1*whole[k] for k, (d, _) in moves.get(j, {}).items()) for j in thirty)
    print('For %d of the %d constants, all others change by less than a tenth of their uncertainty.' % (quiet,
            len(thirty)))
    faults = against_table(folder, lines) + against_figure(folder, uses)
    print('\n%s (%.0f s)' % ('AS THE PAPER HAS IT' if not faults else '%d DIFFERENCES:\n  ' % len(faults)
                             + '\n  '.join(faults), time.time() - begin))
    return 1 if faults else 0


# --- the paper's table and figure -----------------------------------------------------------------------------
IN_TEX = {r'\alpha(0)': 'alpha', 'M_{Z}': 'M_Z', r'\alpha_{s}': 'alpha_s', 'G': 'G', 'v': 'v', 'm_{H}': 'm_H',
          r'm_{\mu}': 'm_mu', r'm_{\tau}': 'm_tau', 'm_{p}': 'm_p', 'm_{s}': 'm_s', 'm_{u}/m_{d}': 'm_u/m_d',
          'm_{s}/m_{ud}': 'm_s/m_ud', 'm_{c}/m_{s}': 'm_c/m_s', 'm_{b}/m_{s}': 'm_b/m_s', 'm_{t}': 'm_t',
          r'\Delta m^{2}_{21}': 'dm21', r'\Delta m^{2}_{31}': 'dm31', r'\Lambda': 'Lambda',
          r'\omega_{b}': 'omega_b', r'\omega_{c}': 'omega_c', r'\theta_{\mathrm{MC}}': 'theta_MC',
          'A_{s}': 'A_s'}


def against_table(folder, lines):
    """the differences from the paper's table tab_values.tex."""
    path, faults = folder/'figures'/'tab_values.tex', []
    if not path.exists():
        return ['no %s' % path]
    printed = [line for line in path.read_text(encoding='utf8').split('\n') if line.count('&') == 12 and
               'Constant' not in line]
    if len(printed) != len(lines):
        return ['the table has %d rows and not %d' % (len(printed), len(lines))]
    for line, (row, takes, counted, (most, with_given, where)) in zip(printed, lines):
        cells = [c.strip() for c in line.replace(r'\\', '').split('&')]
        theirs = [IN_TEX.get(x, x) for x in re.findall(r'\$([^$]+)\$', cells[1])]
        name = ', '.join(row)
        if set(theirs) != set(takes):
            faults.append('%s takes %s; the paper has %s' % (name, ', '.join(takes) or 'none', ', '.join(theirs)
                    or 'none'))
        for count, cell in zip(COUNTS, cells[2:12]):
            if bool(cell) != (count in counted):
                faults.append('%s %s "%s"; the paper differs' % (
                    name, 'counts' if count in counted else 'does not count', COUNTS[count][0]))
        m = re.match(r'([\d.]+)(?: in \$([^$]+)\$)?(?: \(([\d.]+)\))?', cells[12])
        x, decimals = float(m.group(1)), len(m.group(1).partition('.')[2])
        if abs(most - x) > 0.51*10.0**-decimals:
            faults.append('%s moves others by %.2f (%s); the paper has %s' % (name, most, where, cells[12]))
    return faults


NODES = dict(ainv='alpha', mu='m_mu', mp='m_p', G='G', tau='m_tau', ob='omega_b', oc='omega_c',
             theta='theta_MC', ud='m_u/m_d', s_ud='m_s/m_ud', Vcb='V_cb', Vub='V_ub', s12='s12', s13='s13',
             s23='s23', delta='delta', Lam='Lambda', D21='dm21', D31='dm31')
TOGETHER = ('M_Z', 'alpha_s', 'v', 'm_H', 'm_t', 'm_s', 'm_c/m_s', 'm_b/m_s')


def reached(arrows, start):
    """all that can be reached from start along the arrows."""
    seen, todo = set(), [start]
    while todo:
        for a, b in arrows:
            if a == todo[-1] and b not in seen:
                break
        else:
            todo.pop()
            continue
        seen.add(b)
        todo.append(b)
    return seen


def against_figure(folder, uses):
    """the differences from the arrows of the paper's figure of the uses. A use has no arrow of its own where a longer
    path of arrows shows it, and the eight constants that are solved together are one box."""
    path, faults = folder/'figures'/'fig_uses.tex', []
    if not path.exists():
        return ['no %s' % path]
    def node(name):
        return 'together' if name in TOGETHER else name
    ours = {(node(j), node(k)) for k, found in uses.items() for j in found if node(j) != node(k)}
    theirs = set()
    for a, b in re.findall(r'\\draw\[u\] \(([^)]*)\).*?-- \(([^)]*)\);', path.read_text(encoding='utf8')):
        a, b = (NODES.get(x.split('.')[0], 'together') if x[0].isalpha() else 'together' for x in (a, b))
        theirs.add((a, b))
    for a, b in sorted(theirs - ours):
        faults.append('fig_uses.tex has an arrow from %s to %s that the program does not find' % (a, b))
    for a, b in sorted(ours):
        if b not in reached(theirs, a):
            faults.append('%s takes the value of %s, and fig_uses.tex has no path between them' % (b, a))
    return faults


if __name__ == '__main__':
    sys.exit(main(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parent/'paper'))
