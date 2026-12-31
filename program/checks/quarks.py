#!/usr/bin/env python3
"""quarks.py [ALPHA_S ...]: the quarks' masses from their counts, with other strong couplings (the paper's Sec.
Quarks).

QCD carries the counted masses to the scales at which quark masses are quoted, so their comparison with experiment
also tests alpha_s(M_Z). The program gives them with our own coupling, with the one that follows at our bit scale if
the hadrons' share of the running of alpha is that of the e+ e- data, and with the measured one, or with those that
are named. All else is solved again with this coupling in the place of ours.
"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE))
from comparison.measured import GEV, LATEST
from test_no_measured_number import load
from theory.solution import Solution

# MeV at 2 GeV for u, d, s; GeV at their own masses for c, b, t (pdg2026; its errors at 90% confidence over
# 1.645)
SEEN = {'u': (2.16, .04), 'd': (4.70, .04), 's': (92.9, .4), 'c': (1.2729, .0027), 'b': (4.1860, .0036),
        't': (162.5, 1.8)}


def masses(alpha_s):
    """{quark: mass}, the pole mass of the top, and m_H in GeV, with this strong coupling held."""
    s = load(held={'alpha_s': alpha_s}).solution.Solution()
    out = {k: s.quark_mass(k, 2/GEV)*GEV*1e3 for k in 'uds'}
    out.update(c=s.mc*GEV, b=s.mb*GEV, t=s.mt*GEV)
    return out, s.Mt*GEV, s.Mh*GEV


def main(named):
    s = Solution()
    from_data = Solution(near=s, shift=dict(hadrons=LATEST['dalpha_had'].value - s.dhad)).alpha_s
    couplings = [('named', x) for x in named] or [
        ('ours', s.alpha_s), ("with the data's hadrons", from_data), ('measured', LATEST['alpha_s'].value)]
    first = None
    for what, alpha_s in couplings:
        found, pole, higgs = masses(alpha_s)
        first = first or found
        print('alpha_s(M_Z) = %.5f, %s: the top\'s pole %.2f, m_H %.2f GeV' % (alpha_s, what, pole, higgs))
        for k, x in found.items():
            m, e = SEEN[k]
            print('  m_%s %9.4f %-3s  measured %.5g(%.2g), %+.1f sigma, %+.2f%%; %+.2f%% from the first' % (
                k, x, 'MeV' if k in 'uds' else 'GeV', m, e, (x - m)/e, 100*(x/m - 1), 100*(x/first[k] - 1)))
    return 0


if __name__ == '__main__':
    sys.exit(main([float(x) for x in sys.argv[1:]]))
