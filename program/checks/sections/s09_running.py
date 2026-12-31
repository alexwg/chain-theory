"""Secs. S4 (Measurement) and S9 (Fields): alpha_s(M_Z) and the weak angle with another end, scheme, or weight of the
loops at the bit scale, by the whole running.
"""
from math import exp, log, pi

import numpy as np
from scipy.optimize import brentq

from ledger import close, row
from ours import chain, MA
from rules import P


yMa = np.array(P.at_Ma[3], float)
G = P.G
Ma, Mt = P.Ma/G, P.Mt/G
q = P.q


def down(y, mu=Ma):
    """alpha_s(M_Z) and sin^2(M_Z), the latter by the one-loop W and top steps left as they are, from the
    couplings y at mu."""
    z = chain.run_sm(y, mu, Mt)
    a6 = z[2]/(4*pi**2)
    a6t = chain.run_qcd(a6, P.Mt, q.mt, 6)[0]
    a5t = chain.step_a(a6t, 5)
    return pi*chain.run_qcd(a5t, q.mt, P.MZ, 5)[0], chain.inverse_alphas(z)


b0, i0 = down(yMa)
al = lambda d: down(np.concatenate([yMa[:2], [4*pi/(4*pi/yMa[2] + d)], yMa[3:]]))[0]*P.alpha_s/b0


def at_place(s, base=P.alpha_s):
    """alpha_s = 2 alpha at M_a exp(-s) in the place of M_a, with the M_a of light."""
    y = chain.run_sm(yMa, Ma, Ma*exp(-s))
    y = np.array(y)
    y[2] = 4*pi/(chain.inverse_alphas(y)[0]/2)
    return down(y, Ma*exp(-s))[0]*base/b0


slope = lambda x: brentq(lambda d: al(d) - x, -3, 3)
# the measured electroweak couplings and G: alpha_s = 2 alpha at one bit asks for 0.1184 to 0.1189 (p:couplings and
# Sec. S27)
EWM = (0.11885 + 0.1184)/2
lo, hi = slope(0.11851 + 0.00049), slope(0.11851 - 0.00049)
row('agreement', 'the measured alpha_s(M_Z), 0.1185(5), lets 1/alpha_s(M_a) move, least', '0.009', lo,
    note='from our own 0.1191, which the measured G gives too; -0.019 to 0.111 belongs to a tie at 0.1186')
row('agreement', 'most', '+0.076', hi, note='the same')
x = at_place(0.5, EWM)
row('record-principle-proofs', 'MS-bar at M_a exp(-1/2): alpha_s against 0.1185(5), errors', '-19',
    (x - 0.11851)/0.00049, some=0.06,
    note='from the measured couplings and G, 0.1186; from our own, %.1f'%((at_place(0.5) - 0.11851)/0.00049))
row('record-principle-proofs', 'the same (%)', '-8', 100*(x/0.11851 - 1), some=0.09,
    note='on the edge of the digit')
r = 2*exp(-0.5772156649 - 0.5)
row('no-length-in-count', 'the ball as one link, alpha_s(M_Z)', '0.112', at_place(-log(r)),
    note='from our own 0.1191')
d = 7/6/(2*pi)*log(MA/1e16)
row('reading-premises', 'the weak angle, for each unit of w_2 - w_Y', '0.0048', d/2/P.inv5)
e = (al(-d*0.1) - al(d*0.1))/0.2
row('reading-premises', 'alpha_s(M_Z), for each unit of w', '0.018', e,
    note='one loop above 10^16 GeV, the whole running below')
row('reading-premises', 'w that the measured alpha_s gives, with this slope', '0.97', 1
    + (0.11851 - P.alpha_s)/e)
row('reading-premises', 'its error', '0.03', 0.00049/e)
close()
