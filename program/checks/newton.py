#!/usr/bin/env python3
"""newton.py: our G beside each of its seventeen measurements, and beside their means (the paper's Sec. Gravity).

Sixteen are those of CODATA 2022 (codata2022, Table XXX; arXiv:2409.03787), and the seventeenth is that of NIST
(nist2026g), made with the balance of BIPM-14.
"""
import sys
from math import log, sqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE))
from comparison.measured import BIT_SCALE_BY_G, LATEST, NEWTON, NEWTON_ERROR
from theory.gravity import BIT_SCALE, newton

# name: (1e11 G in m^3 kg^-1 s^-2, its uncertainty in the fifth decimal)
MEASUREMENTS = {
    'NIST-82': (6.67248, 43), 'TR&D-96': (6.6729, 50), 'LANL-97': (6.67398, 70), 'UWash-00': (6.674255, 9.2),
    'BIPM-01': (6.67559, 27), 'UWup-02': (6.67422, 98), 'MSL-03': (6.67387, 27), 'HUST-05': (6.67222, 87),
    'UZur-06': (6.67425, 12), 'HUST-09': (6.67349, 18), 'BIPM-14': (6.67554, 16), 'LENS-14': (6.67191, 99),
    'UCI-14': (6.67435, 13), 'HUST-18, period': (6.674184, 7.8), 'HUST-18, acceleration': (6.674484, 7.7),
    'JILA-18': (6.67260, 25), 'NIST-26': (6.67387, 38)}
SIXTEEN = [name for name in MEASUREMENTS if name != 'NIST-26']
FACTOR = 3.9  # by which CODATA multiplies the uncertainties


def mean(names):
    """(weighted mean, its uncertainty, chi-squared)."""
    x, e = zip(*((v, u*1e-5) for v, u in (MEASUREMENTS[name] for name in names)))
    w = [1/u**2 for u in e]
    m = sum(a*b for a, b in zip(w, x))/sum(w)
    return m, 1/sqrt(sum(w)), sum(((a - m)/u)**2 for a, u in zip(x, e))


def main():
    ours = newton(BIT_SCALE)*BIT_SCALE_BY_G**2*4*log(2)*NEWTON
    print('ours, by the light of the electron, 1e-11 m^3 kg^-1 s^-2: %.6f' % ours)
    for name, (x, u) in MEASUREMENTS.items():
        print('  %-24s %.6f(%.1f)  ours %+.2f sigma, %+.0f ppm' % (name, x, u, (ours - x)/u*1e5,
                (ours/x - 1)*1e6))
    print('their means, with the scale factor of the Particle Data Group or that of CODATA')
    for what, names, factor in (
            ("CODATA's sixteen", SIXTEEN, None), ("  with CODATA's own factor", SIXTEEN, FACTOR),
            ('all seventeen', list(MEASUREMENTS), None), ("  with CODATA's own factor", list(MEASUREMENTS), FACTOR),
            ('NIST-26 in the place of BIPM-14', [n for n in MEASUREMENTS if n != 'BIPM-14'], None),
            ('  and without BIPM-01', [n for n in MEASUREMENTS if n[:4] != 'BIPM'], None)):
        m, e, chi2 = mean(names)
        s = factor or max(1.0, sqrt(chi2/(len(names) - 1)))
        print('  %-34s %.5f(%.1f)  chi2 %.1f for %d, factor %.2f: ours %+.2f sigma' % (
            what, m, e*s*1e5, chi2, len(names) - 1, s, (ours - m)/(e*s)))
    latest = LATEST['G']
    for what, x, e in (('CODATA 2022', NEWTON, NEWTON_ERROR), ('its mean with NIST-26, as we compare', latest.value,
                                                               latest.up)):
        print('  %-38s %.6f(%.0f): ours %+.2f sigma' % (what, x, e*1e6, (ours - x)/e))
    return 0


if __name__ == '__main__':
    sys.exit(main())
