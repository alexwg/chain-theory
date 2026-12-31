"""The first half of Sec. S15 (Couplings): the records, other counts of 1/alpha(0), and what the measured
values ask for.
"""
import math
from math import log, pi, sqrt

from mpmath import mp as MP, mpf, sqrt as Q
from scipy.optimize import brentq

from ledger import close, row, same
from ours import AINV, ALPHA, chain, MUON, PROTON
from rules import alpha_inv, MEAS, MU_E, O, P


W = {1: 79, 2: 48, 3: 42, 6: 3}
S = sum(n*sqrt(k) for k, n in W.items())
N = 31104
a = lambda s, n=N: n/s
mp = lambda k: (9*k/67)**2*(PROTON/(2871/67)**2)
s2, s3, s6 = sqrt(2), sqrt(3), sqrt(6)
same('configuration', 'the register', 31104, 24*36*36)
same('records-slots', 'operators by pair of slots', (24, 24, 64, 24, 24, 9, 169),
     (8*3, 8*3, 8*8, 8*3, 8*3, 3*3, 4*24 + 64 + 9))
same('records-slots', 'at one end, at two, odd, even', (73, 96, 79, 79),
     (64 + 9, 96, (169 - 11)//2, (169 - 11)//2))
same('count-by-traces', 'the four sizes by traces', (79, 48, 42, 3),
     ((172 + 82 + 70 - 8)//4, (172 + 82 - 70 + 8)//4, (172 - 82 + 70 + 8)//4, (172 - 82 - 70 - 8)//4))
same('nine-records', 'the trace', 319, sum(n*k for k, n in W.items()))


# a:tab:s-configs, every row by its slots
def records(d, measured, open_links):
    """pairs of letters at two slots, and the three commutators of a qubit slot: letters at the shared end and
    at the far end of each link that the measurements record."""
    far = [t*t - 1 for t in measured]
    recorded = far + ([t*t - 1 for t in open_links] if d == 2 and open_links else [])
    k = len(recorded)
    slots = [d*d - 1]*k + recorded
    return sum(slots[i]*slots[j] for i in range(len(slots)) for j in range(i)) + 3


def dim(d, measured, open_links):
    r = 1
    whole = d == 2
    return math.prod((d*t)**2 for t in measured)*math.prod(((d*t)**2 if whole else (d*d - 1)*(t*t - 1))
            for t in open_links)


T = [(2, (2, 3), (), 2**6*3**2, 102), (2, (3, 3), (), 2**4*3**4, 172), (3, (2, 2), (), 2**4*3**4, 172),
     (2, (2, 2), (2,), 2**12, 138), (2, (2, 2, 2), (), 2**12, 138), (2, (2, 3), (2,), 2**10*3**2, 213),
     (2, (2, 2), (3,), 2**10*3**2, 213), (2, (2, 2, 3), (), 2**10*3**2, 213), (2, (3, 3), (2,), 2**8*3**4, 313),
     (2, (2, 3), (3,), 2**8*3**4, 313), (2, (2, 3, 3), (), 2**8*3**4, 313), (3, (2, 2), (2,), 2**7*3**5, 172),
     (2, (3, 3), (3,), 2**6*3**6, 438), (2, (3, 3, 3), (), 2**6*3**6, 438), (3, (2, 2, 2), (), 2**6*3**6, 172),
     (3, (2, 2), (3,), 2**10*3**4, 172), (3, (2, 2), (2, 2), 2**10*3**6, 172),
     (3, (2, 2, 2), (2,), 2**9*3**7, 172), (3, (2, 2, 2, 2), (), 2**8*3**8, 172),
     (3, (2, 2), (2, 3), 2**13*3**5, 172), (3, (2, 2, 2), (3,), 2**12*3**6, 172),
     (3, (2, 2), (3, 3), 2**16*3**4, 172)]
for d, r, u, n, k in T:
    same('configuration', 'readout dimension and records', (n, k),
         (dim(d, r, u), records(d, r[:2] if d == 3 else r, u)))
same('configuration', 'the object among the 23 by readout dimension', 13, 1 + 1
     + sum(n < 31104 for *_, n, _ in T), note='the least, 256, stands above the rows of the table')
row('why-whole-r', '1/alpha(0)', '137.035999189566155', AINV, some=1e-13)
MP.dps = 60
ex = mpf(31104)/(79 + 48*Q(2) + 42*Q(3) + 3*Q(6))
same('why-whole-r', '1/alpha(0) to 48 decimals', '137.035999189566155029183744020866799566408684673854',
     str(MP.nstr(ex, 51)))
same('why-whole-r', 'alpha(0), cut at 30 decimals', '0.007297352563662260254797635588', str(1/ex)[:32])
# other counts
for l, nm, pr, x in (('configuration', 'no measurement at the qubit, m_mu/m_e', '166', (1017/79)**2),
                     ('configuration', 'a letter kept on the link of its measurement', '184.0',
                      a(36*s3 + 28 + 24*s2 + 24 + 6*s3 + 3 + 3*s6)),
                     ('configuration', 'the same without the commutators', '192.4',
                      a(36*s3 + 28 + 24*s2 + 24 + 6*s3 + 3)),
                     ('configuration', 'no third link', '5.7', a(S, 1296)),
                     ('configuration', 'one to a qutrit', '365', a(S, 1296*64)),
                     ('configuration', 'one to a ququart', '685', a(S, 1296*120)),
                     ('configuration', 'two unmeasured links', '3289', a(S, 1296*576)),
                     ('configuration', 'any of the three types, ways added', '1188', a(S, 1296*208)),
                     ('configuration', 'the plane of the link alone', '79',
                      alpha_inv({1: 24, 2: 18, 3: 12, 6: 3}, 16*16*24)),
                     ('configuration', 'the third direction as left over', '94',
                      alpha_inv({1: 33, 2: 24, 3: 16, 6: 3}, 20*20*24)),
                     ('why-exchange-eigenbasis', 'the three sums in the count', '135.2', a(S + 3)),
                     ('why-exchange-eigenbasis', 'the eight differences at the qutrit', '129.2', a(S + 8*s3)),
                     ('nine-records', 'the letters alone come back', '131.4', a(S - 36*s3 + 72)),
                     ('nine-records', 'each record keeps its ways', '108.5', a(64*2 + 96*s2 + 9*s3 + 3*s6)),
                     ('nine-records', 'the 51 odd records with no state', '176.8', a(S - 51)),
                     ('closed-form', 'the 51 no records', '176.75', a(S - 51)),
                     ('nine-records', 'the six counted at the qubits', '138.20', a(S - 6*s3 + 6*s2)),
                     ('nine-records', 'the commutators too', '139.03', a(S - 6*s3 + 6*s2 - 3*s6 + 6)),
                     ('closed-form', 'light passes the pair for the opposite as well', '115.4',
                      a(S + 28*(s3 - 1) + 48*(s2 - 1) + 3*(s3 - 1))),
                     ('definitional-identification', 'not at all', '180.8', a(172)),
                     ('definitional-identification', 'there and back', '97.5', a(319)),
                     ('strength-place', 'the four pairs of docks apart', '34.3', AINV/4),
                     ('strength-place', 'after two places, 1 in', '18779', AINV**2),
                     ('share-count', 'each counts once', '180.8', a(172)),
                     ('share-count', 'with every order at every end recorded', '162.8', a(191)),
                     ('share-count', 'each keeps its ways', '108.5', a(64*2 + 96*s2 + 9*s3 + 3*s6)),
                     ('strength-reasoned', 'the light of an e-fold', '87.2', AINV*2/pi),
                     ('strength-reasoned', 'half as often', '274', 2*AINV),
                     ('strength-reasoned', 'a clock that records the crossings', '174', AINV*4/pi),
                     ('strength-reasoned', 'two bits to a swap', '193.8', AINV*s2),
                     ('strength-reasoned', 'the halves of a tick', '68.5', AINV/2),
                     ('strength-rivals', 'the square of the charge', '1722', 4*pi*AINV),
                     ('strength-rivals', 'one unit of flux', '861', 2*pi*AINV),
                     ('strength-rivals', 'a clock', '174', AINV*4/pi),
                     ('strength-rivals', 'one unit of rapidity', '87.2', AINV*2/pi),
                     ('strength-rivals', 'from place to place', '43.6', AINV/pi),
                     ('strength-rivals', 'a whole cycle', '21.8', AINV/2/pi),
                     ('strength-rivals', 'one swap of annihilation', '45.7', AINV/3),
                     ('strength-rivals', "the spin's qubit alone", '111.9', AINV*sqrt(2/3)),
                     ('strength-rivals', 'the root', '11.7', sqrt(AINV)),
                     ('strength-rivals', 'the sign for certain, 1/sqrt(2 alpha)', '8.3', sqrt(AINV/2)),
                     ('strength-rivals', 'light beside the light that does not come', '136.036', AINV - 1),
                     ('strength-rivals', 'the sine', '137.0348', 1/math.asin(ALPHA)),
                     ('strength-rivals', 'the tangent', '137.0384', 1/math.atan(ALPHA)),
                     ('strength-rivals', 'two light bodies', '137.0369', AINV + ALPHA/8),
                     ('strength-place', 'if it were that of one link', '169', 2*AINV - float(P.at_Ma[0]))):
    row(l, nm, pr, x)
v = lambda third: ((36*36*third - 16)/46640)**2*O['v']
row('configuration', 'v with no third arm (GeV)', '0.19', v(1))
row('configuration', 'v with one to a qutrit (TeV)', '1.2', v(81)/1e3)
row('nine-records', 'm_p/m_e, the letters alone', '2274', mp(319 + 36))
row('nine-records', 'm_p/m_e, the six at the qubits', '1767.7', mp(313))
row('nine-records', 'the commutators too', '1700.6', mp(307))
row('nine-records', 'the two first powers alike', '918', PROTON/2)
row('closed-form', 'm_p/m_e without the 51', '1296', mp(268))
same('closed-form', 'the up quarks then', (58, 121), (58, 172 - 51))
row('closed-form', 'm_c/m_s then', '12.3', O['cs']*(58/121)/(79/172))
# measured values
A0, dA = MEAS['ainv']
row('alpha-comparison', 'our value less CODATA (errors)', '0.6', (AINV - A0)/dA)
row('alpha-comparison', 'less the electron moment', '1.6', (AINV - 137.035999166)/1.5e-8)
row('alpha-comparison', 'less rubidium', '-1.5', (AINV - 137.035999206)/1.1e-8)
row('alpha-comparison', 'less cesium', '5.3', (AINV - 137.035999046)/2.7e-8)
row('alpha-comparison', 'the same, in 10^-7 %', '1', (AINV - 137.035999046)/AINV*1e9)
row('alpha-comparison', 'the electron moment, in 10^-8 %', '2', (AINV - 137.035999166)/AINV*1e10)
row('alpha-comparison', 'rubidium, in 10^-8 %', '-1', (AINV - 137.035999206)/AINV*1e10)
wp = lambda x: (2871/67)**2*(1 - x**3)*(1 - x**3 - x*x*(1 - x)/3)
i = lambda m: 1/brentq(lambda x: wp(x) - m, 0.007, 0.0076, xtol=1e-16)
MP_, dM = MEAS['mp']
row('alpha-comparison', '1/alpha that the measured m_p/m_e gives', '137.035977', i(MP_))
row('alpha-comparison', 'its error, in 10^-6', '64', (i(MP_ + dM) - i(MP_ - dM))/2*1e6)
f = AINV - float(P.at_Ma[0])
al = 1/(2*(AINV + f) - 2*f - AINV)
row('alpha-comparison', 'taken at the bit scale: alpha_s(M_Z)', '0.041',
    1/(1/O['als'] + (AINV - float(P.at_Ma[0]))/2), some=0.02)
x1 = 3/8/pi*float(1/chain.ALPHA_EFF_MU)**(-1)
x2 = 3/8/pi/(float(1/chain.ALPHA_EFF_MU) + f)
row('alpha-comparison', "the muon's mass low (errors)", '7.6e3', (x1 - x2)*MU_E/MEAS['mu'][1])
row('strength-reasoned', 'c - 1 that the measured strength asks for, in 10^-10', '0.9', (AINV/A0 - 1)*1e10)
row('strength-reasoned', 'its error', '1.5', dA/A0*1e10)
lead = (2871/67)**2
k = 1 + (1 - MP_/PROTON)*0
row('strength-reasoned', 'kappa, by the measured m_p/m_e and strength', '1.0000001', A0/i(MP_), some=1.5e-7)
row('strength-reasoned', 'v asks at each side of a turn for', '1.00000', sqrt(246.21965/O['v']))
row('strength-reasoned', 'the strength over the chance, its error in 10^-7', '4',
    (i(MP_ + dM) - i(MP_ - dM))/2/A0*1e7, some=0.3)
b = (7 + 11/6)/(2*pi)
row('strength-rivals', 'e-folds higher at 274', '49', AINV/2/b)
row('strength-rivals', 'gravity weaker, lg', '42', 2*AINV/2/b/log(10))
row('strength-rivals', 'e-folds higher at 1722', '560', (4*pi*AINV - AINV)/2/b, some=0.02)
row('strength-rivals', 'the closest, in standard deviations', '4e4', ALPHA/8/dA)
D = 2/(3*pi)
row('share-count', "the electron's pairs", '10.8', D*log(P.Ma))
row('share-count', "the muon's", '9.7', D*log(P.Ma/MUON))
row('share-count', "the tau's", '9.1', D*log(P.Ma/P.m_tau))
row('share-count', 'the difference at the counts', '1.13', 2*D*log(963/67))
row('share-count', '1/alpha at one bit', '104.64', float(P.at_Ma[0]))
row('strength-reasoned', 'at one link', '104.6', float(P.at_Ma[0]))
# the count by hand, tab:alphahand
for l, pr, x in ((11, '62.354', 36*s3), (12, '67.882', 48*s2), (13, '10.392', 6*s3), (14, '7.348', 3*s6),
                 (16, '226.977', S), (17, '137.036', AINV)):
    row('tab_alphahand', 'the count by hand', pr, x)
row('tab_alphahand', 'odd records add up', '226.977', 79 + 36*s3 + 48*s2 + 6*s3 + 3*s6)
close()
