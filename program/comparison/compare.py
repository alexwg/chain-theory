"""compare: our values against the measured ones, and chi-squared (the paper's Sec. Experiment).

A difference in sigma_exp is ours less the measured, in units of the uncertainty of the measurement on the side of
our value. Our own uncertainty stands beside it and never enters it. A value enters a chi-squared where the
experiment is the less precise side. Where our calculation is, the value stands apart, with its difference in
percent. LEFT_OUT lists the values that enter no chi-squared for another reason.
"""
from collections import namedtuple
from math import inf, nan

import numpy as np
from scipy.interpolate import PchipInterpolator
from scipy.stats import chi2 as chi2_distribution

from . import measured
from .measured import AVERAGE, LATEST, NEUTRINOS, SIGNIFICANCE
from .values import LISTS, ROWS

# in no chi-squared, and why
LEFT_OUT = {
    'R_7_10.5': 'it tests alpha_s once more', 'R_3.1_3.7': 'it tests alpha_s once more',
    'lithium': 'the oldest stars may have destroyed most of it',
    'g_T': 'the data measure only a part of the tensor charge'}
# values near zero, not yet detected, for which a percentage has no meaning
NOTHING_SEEN = ('r', 'running', 'f_NL_local', 'f_NL_equilateral', 'm_beta^2')
Line = namedtuple('Line', 'key label group ours own measured error percent sigma tested dagger source how')


def error_beside(entry, x, key=None):
    """the measurement's uncertainty on the side of our value x. Where ranges of 1, 2, and 3 sigma are published, it
    is the difference over the number of sigma, interpolated between them."""
    side = entry.up if x > entry.value else entry.down
    if not isinstance(side, tuple):
        return side
    d = abs(x - entry.value)
    knots = [0.0] + [abs(z - entry.value) for z in side]
    if d < 1e-3*knots[1]:
        return knots[1]
    if key == 'delta' and measured.DELTA_PROFILE[0][0] <= x <= measured.DELTA_PROFILE[0][-1]:
        return d/float(np.interp(x, *measured.DELTA_PROFILE))
    if d >= knots[-1]:
        return knots[-1]/3
    return d/float(PchipInterpolator(knots, [0, 1, 2, 3])(d))


def lines(values, own, data='latest'):
    """one line for each of the 195 values."""
    out = []
    for key, label, group in ROWS:
        if key in SIGNIFICANCE:
            sigma, dagger, source = SIGNIFICANCE[key]
            out.append(Line(key, label, group, nan, 0.0, nan, nan, nan, sigma, True, dagger, source,
                            'its source gives the difference in sigma alone'))
            continue
        entry = AVERAGE.get(key, LATEST[key]) if data == 'published' else LATEST[key]
        x, center, error = values[key], entry.value, error_beside(entry, values[key], key)
        if key == 'f_pi':  # what is measured is f_pi |V_ud|
            center, error = center/values['V_ud'], error/values['V_ud']
        percent = 100*(x - center)/abs(center) if center and x and key not in NOTHING_SEEN else nan
        out.append(Line(key, label, group, x, own[key], center, error, percent, (x - center)/error,
                        own[key] <= error, entry.dagger, entry.source, entry.how))
    return out


def neutrino_table(values):
    """chi-squared of the six values of the neutrinos together, by the published table in six dimensions."""
    x = [values[k] for k in NEUTRINOS]
    x[3] -= x[1]*1e-2/2  # |Dm^2| = Dm^2_31 - Dm^2_21/2, in the units of the table
    x[5] /= 180
    at = measured.NEUTRINO_TABLE
    z = (np.array(x) - at['center'])/at['unit']
    return float(at['value'] + np.dot(at['gradient'], z) + z@np.array(at['hessian'])@z/2)


def total(some, values, data='latest'):
    """(chi-squared, number of values, p) of the tested lines, with the published correlations."""
    kept = {line.key: line.sigma for line in some if line.tested and line.key not in LEFT_OUT}
    whole_table = set(NEUTRINOS) <= set(kept)
    keys = [k for k in kept if not (whole_table and k in NEUTRINOS)]
    correlations = {(a, b): r for a, b, r in measured.CORRELATIONS}
    if data == 'latest':
        correlations.update({(a, b): r for a, b, r in measured.LATEST_CORRELATIONS})
    C = np.eye(len(keys))
    for (a, b), r in correlations.items():
        if a in keys and b in keys:
            i, j = keys.index(a), keys.index(b)
            C[i, j] = C[j, i] = r
    d = np.array([kept[k] for k in keys])
    chi2 = (float(d@np.linalg.solve(C, d)) if keys else 0.0) + (neutrino_table(values) if whole_table else 0.0)
    n = len(kept)
    return chi2, n, float(chi2_distribution.sf(chi2, n)) if n else 1.0


def within(some, sigmas=2):
    """how many of the lines lie within this many sigma_exp."""
    return sum(abs(line.sigma) <= sigmas for line in some)


def of_list(all_lines, name):
    """the lines of one list, the largest differences first."""
    mine = [line for line in all_lines if line.group in LISTS[name]]
    return sorted(mine, key=lambda line: -abs(line.sigma) if line.sigma == line.sigma else -inf)
