#!/usr/bin/env python3
"""choices.py [FOLDER]: chi-squared of the 60 values under other choices of the data, and with other counts of the
quarks (the Supplement's Sec. Experiment, tab:s-steps and tab:s-newer, and its Sec. Quarks).

A value enters where the experiment is the less precise side, as in the main table. The steps and the rows of the two
tables are compared with those of the paper in FOLDER (../paper by default).
"""
import re
import sys
import warnings
from contextlib import contextmanager
from math import hypot, sqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE))
from comparison import compare, measured
from comparison.texlabels import with_numbers
from comparison.values import (CONSTANTS, FOLLOW, LISTS, Ours, of_the_hadrons, of_the_perturbations, of_the_point,
                               of_the_sky)
from test_no_measured_number import load

SIXTY = LISTS[CONSTANTS] + LISTS[FOLLOW]
HEAVY = ('m_c/m_s', 'm_b/m_s', .4)  # correlations that belong to some of the choices
CHARMED = ('V_cs', 'V_cd', .21)

# {value: (measured, its uncertainty)}: the latest measurements without the steps of tab:s-steps
WITHOUT_STEPS = {'m_s/m_ud': (27.290, .050), 'm_u/m_d': (.4773, .0149), 'm_c/m_s': (11.739, .0314),
          'V_ud': (.97399, .00035), 'phi_2': (87.0, (11.8, 4.7)), 'V_cs': (.96818, .00387),
          'V_cd': (.22534, .00164), 'dalpha_had': (.027624, .000103), 'sin2phi_1': (.712416, .00986),
          'V_cb': (.041411, .001424), 'phi_s': (-.056, .013), 'Bs_mumu': (3.37, .22)}
SHORT_DISTANCE = {'V_cs': (.96818*1.009, hypot(.00387, .0097)), 'V_cd': (.22534*1.009, hypot(.00164, .0023))}
FOUR_FLAVORS = {'m_s/m_ud': (27.288, hypot(.063, .011)), 'm_u/m_d': (.465, .024), 'm_c/m_s': (11.737, .032)}
FOUR_PUBLISHED = {'m_s/m_ud': (27.208, .082), 'm_u/m_d': (.465, .024), 'm_c/m_s': (11.745, .030)}
THREE_FLAVORS = {'m_s/m_ud': (27.42, .12), 'm_u/m_d': (.485, .019), 'm_c/m_s': (11.82, .16)}
NO_LOOPS = {'sin2phi_1': WITHOUT_STEPS['sin2phi_1']}
# name: (which data, the values that it changes, the correlations in the place of the latest ones)
CHOICES = {
    'three ratios of quark masses with four flavors alone': ('latest', FOUR_FLAVORS, None),
    '  the same on the published averages': ('published', FOUR_PUBLISHED, None),
    'm_s/m_ud with four flavors alone': ('latest', {'m_s/m_ud': FOUR_FLAVORS['m_s/m_ud']}, None),
    'm_u/m_d with four flavors alone': ('latest', {'m_u/m_d': FOUR_FLAVORS['m_u/m_d']}, None),
    'three ratios with three flavors, on the published averages': ('published', THREE_FLAVORS, None),
    '|V_ud| of the published average': ('latest', {'V_ud': None}, None),
    '|V_ud| by the best data on the neutron alone': ('latest', {'V_ud': (.97389, .00038)}, None),
    "the running of alpha with CMD-3's pions": ('latest', {'dalpha_had': (.02775, .00012)}, None),
    'the running of alpha by the evaluation of 2019 (davier2019)': ('latest', {'dalpha_had': (.027613, .000103)},
                                                                    None),
    "a second evaluation with CMD-3's pions": ('latest', {'dalpha_had': (.02771, .00005)}, None),
    'sin 2 phi_1 without the loops': ('latest', NO_LOOPS, None),
    'D_s -> l nu at short distances and with photons alone': ('latest', SHORT_DISTANCE, [HEAVY, CHARMED]),
    'both of these': ('latest', dict(NO_LOOPS, **SHORT_DISTANCE), [HEAVY, CHARMED])}
# the steps of tab:s-steps, one after another, up to the latest data. None: the value of the latest data
STEPS = (
    ('m_s/m_ud: the errors widened once', {'m_s/m_ud': (27.332, .037)}, [CHARMED]),
    ("m_s/m_ud: the lattice's pion", {'m_s/m_ud': None}, [CHARMED]),
    ('m_c/m_s and m_b/m_s: the shared error', {}, [CHARMED, HEAVY]),
    ('|V_cs| and |V_cd|: short distances and photons', SHORT_DISTANCE, [CHARMED, HEAVY]),
    ('phi_2: the electroweak loops', {'phi_2': None}, [CHARMED, HEAVY]),
    ('|V_cs| and |V_cd|: the whole loop', {'V_cs': None, 'V_cd': None}, None),
    ('sin 2 phi_1: the loops', {'sin2phi_1': None}, None), ('phi_s: the loops', {'phi_s': None}, None))
# the rows of tab:s-newer: the latest data of one row in the published averages, with their correlations
ROWS = (('m_s/m_ud, m_c/m_s', [HEAVY]), ('V_ud', []), ('phi_2', []), ('V_cs, V_cd', [('V_cs', 'V_cd', .30)]),
        ('dalpha_had', []), ('sin2phi_1', []), ('V_cb', []))


@contextmanager
def changed(data, values, correlations=None):
    """while such a block runs, other measured numbers. None: the number of the other table."""
    table, other = ((measured.AVERAGE, measured.LATEST) if data == 'published'
                    else (measured.LATEST, measured.AVERAGE))
    old, old_correlations = dict(table), list(measured.LATEST_CORRELATIONS)
    for key, x in values.items():
        if x is None:
            table[key] = other[key]
        else:
            up, down = x[1] if isinstance(x[1], tuple) else (x[1], x[1])
            table[key] = old.get(key, measured.LATEST[key])._replace(value=x[0], up=up, down=down)
    if correlations is not None:
        measured.LATEST_CORRELATIONS[:] = correlations
    try:
        yield
    finally:
        table.clear()
        table.update(old)
        measured.LATEST_CORRELATIONS[:] = old_correlations


def total(values, own, data, keep=None, leave=()):
    """(chi-squared, number, p) of the 60. keep: the values that are tested, where they are given."""
    lines = [x for x in compare.lines(values, own, data) if x.group in SIXTY and x.key not in leave]
    if keep is not None:
        lines = [x._replace(tested=x.key in keep) for x in lines]
    return compare.total(lines, values, data)


def tested(values, own, data):
    """the names of the values that are tested."""
    return {x.key for x in compare.lines(values, own, data) if x.tested}


def as_measured(key):
    """the latest measured value in the form of the lists above."""
    x = measured.LATEST[key]
    return x.value, (x.up, x.down)


def steps(values, own):
    """[(step, change of chi-squared)] of tab:s-steps."""
    keep, so_far, last, out = tested(values, own, 'latest'), dict(WITHOUT_STEPS), None, []
    latest = {key: as_measured(key) for key in WITHOUT_STEPS}
    for name, change, correlations in (('', {}, [CHARMED]),) + STEPS:
        so_far.update((k, latest[k] if x is None else x) for k, x in change.items())
        with changed('latest', so_far, correlations):
            x = total(values, own, 'latest', keep)[0]
        if last is not None:
            out.append((name, x - last))
        last = x
    return out


def rows(values, own):
    """[(row, change of chi-squared)] of tab:s-newer."""
    keep, out = tested(values, own, 'published'), []
    start = total(values, own, 'published', keep)[0]
    for name, correlations in ROWS:
        if name == 'dalpha_had':  # with the latest data, ours is less precise, and the value leaves the total
            out.append((name, total(values, own, 'published', keep - {name})[0] - start))
            continue
        old = list(measured.CORRELATIONS)
        pairs = {c[:2] for c in correlations}
        measured.CORRELATIONS[:] = [c for c in old if c[:2] not in pairs] + correlations
        with changed('published', {k: as_measured(k) for k in name.split(', ')}):
            out.append((name, total(values, own, 'published', keep)[0] - start))
        measured.CORRELATIONS[:] = old
    return out


# --- other counts of the quarks, which the data exclude --------------------------------------------------------
def first_step(down=1.0, up=1.0):
    """an edit of the quarks' matrices: factors on the first step of the down and of the up quarks."""
    more = '    for M, f in ((Md, %r), (Mu, %r)):\n        M[0, 1] *= f\n        M[1, 0] *= f\n' % (down, up)
    return [('    return Mu, Md\n', more + '    return Mu, Md\n')]


def open_color(masses=0.0, mixing=-1.0):
    """an edit of the color that the down quark leaves open, in the masses and in the mixing."""
    return [('Mu, Md = texture(0.0)', 'Mu, Md = texture(%r)' % masses),
            ('B = texture(-1.0)[1]', 'B = texture(%r)[1]' % mixing)]


ALTERNATIVES = {
    'ours': [],
    'the down quarks\' label with the chance 7/16': first_step(sqrt((4/9)/(7/16))),
    '-1/9 open colors of the down quark in the masses': open_color(-1/9),
    '-1/9 in the masses and -8/9 in the mixing': open_color(-1/9, -8/9),
    '-8/9 in the mixing': open_color(0.0, -8/9),
    'the six ways of the down quark with the weight 6.08': first_step(sqrt(6.08/6)),
    'the label with the chance 0.4425 in both first steps': first_step(sqrt((4/9)/0.4425), sqrt((4/9)/0.4425)),
    'the label with a norm for each way, 1.494': first_step(1.494/1.5, 1.494/1.5),
    'the label with a norm for each way, 1.506': first_step(1.506/1.5, 1.506/1.5),
    'one way more in each network of a quark': [('\nRECORDS = ', '\nQUARK = [86, 1134, 4482]\nRECORDS = ')]}


def values_with(edits, ours):
    """all of our values, with the text of the theory edited."""
    used = []

    def edit(text):
        for old, new in edits:
            if old in text:
                used.append(old)
                text = text.replace(old, new)
        return text
    T = load(edit={'mixing': edit, 'counts': edit})
    assert len(used) == len(edits)
    s = T.solution.Solution(near=ours.s)
    out = dict(ours.values, **of_the_point(s))
    out.update(of_the_hadrons(s))
    out.update(of_the_perturbations(ours.perturbations))
    out.update(of_the_sky(s, T.cosmology.Sky(s), ours.perturbations, out['tau_n']))
    return {k: float(x) for k, x in out.items()}


def printed(folder, label):
    """the changes in the last column of one of the paper's two tables."""
    text = (folder/'supplement.tex').read_text(encoding='utf8')
    text = text[text.index(r'\caption{\label{%s}' % label):]
    out = []
    for line in text[:text.index(r'\end{tabular}')].split('\n'):
        m = re.search(r'& \$([-+]\d+\.\d)\$(?:, now apart)? \\\\', line)
        if m and 'emph{all}' not in line and 'others' not in line:
            out.append(float(m.group(1)))
    return out


def main(folder):
    ours = Ours()
    values, own = ours.values, ours.uncertainty()

    def show(name, x):
        print('  %-70s %7.2f for %d, p %.2g' % (name, *x))
    print('CHI-SQUARED OF THE 60')
    for data in ('published', 'latest'):
        show('the %s data' % data, total(values, own, data))
        show('  without alpha_s', total(values, own, data, leave=('alpha_s',)))
        show('  without delta', total(values, own, data, leave=('delta',)))
    for name, (data, change, correlations) in CHOICES.items():
        with changed(data, change, correlations):
            show(name, total(values, own, data))
    faults, paper = 0, (folder/'supplement.tex').exists()
    for title, mine, label in (('WHAT THE AVERAGES LEAVE OUT, {tab:s-steps}', steps(values, own), 'tab:s-steps'),
                               ('THE LATEST DATA, {tab:s-newer}', rows(values, own), 'tab:s-newer')):
        print('%s: the change of chi-squared, and that of the paper' % with_numbers(title))
        theirs = printed(folder, label) if paper else [None]*len(mine)
        faults += len(theirs) != len(mine)
        for (name, x), there in zip(mine, theirs):
            fits = there is None or abs(x - there) < 0.051
            faults += not fits
            print('  %-70s %+7.2f  %s%s' % (name, x, there, '' if fits else '  DIFFERS'))
    warnings.filterwarnings('ignore', 'The iteration')  # for some of them, the norms have no exact solution
    print("OTHER COUNTS OF THE QUARKS: chi-squared with the published averages, and with the latest data")
    keep = {data: tested(values, own, data) for data in ('published', 'latest')}
    for name, edits in ALTERNATIVES.items():
        there = values_with(edits, ours)
        print('  %-70s %7.2f %7.2f' % (name, *(total(there, own, data, keep[data])[0] for data in keep)))
    print('AGREES' if not faults else '%d numbers of the tables DIFFER' % faults)
    return 1 if faults else 0


if __name__ == '__main__':
    sys.exit(main(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parent/'paper'))
