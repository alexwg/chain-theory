"""Sec. S15, the count of alpha(0): the table of configurations, the records, and other counts."""
from itertools import combinations_with_replacement as cwr
from math import asin, atan, cos, exp, log, pi, sin, sqrt

from scipy.optimize import brentq

from ledger import close, row
from ours import AINV, AL, base, chain, GEV, MA, our


M = 'model.tex:'


# --- the configurations
def conf(center):
    out = []
    for n in range(2, center + 2):
        for k in range(1, n + 1):
            for r in cwr((2, 3), k):
                for u in cwr((2, 3), n - k):
                    out.append((center, r, u))
    return out


allc = conf(2) + conf(3)
bounded = [x for x in allc if all(x[0]*e <= 6 for e in x[1])]
measurable = [x for x in bounded if len(x[1]) >= 2]
row('configuration', 'configurations', '76', len(allc))
row('configuration', 'at a qubit center', '23', len(conf(2)))
row('configuration', 'at a qutrit center', '53', len(conf(3)))
row('configuration', 'admitted by the measurement bound', '42', len(bounded))
row('configuration', 'measurable', '23', len(measurable))
row('configuration', 'measurable with the links at the bound', '16',
    sum(len(x[1]) + len(x[2]) == x[0] + 1 for x in measurable))
row('configuration', 'left at a qubit center with (2,2) measurements alone', '4',
    sum(x[0] == 2 and set(x[1]) == {2} for x in measurable))


def size(x):
    # at a qubit center, the measurements fix the ends of the unmeasured link
    ctr, r, u = x
    N = 1
    for e in r:
        N *= (ctr*e)**2
    for e in u:
        N *= (ctr*e)**2 if ctr == 2 else (ctr**2 - 1)*(e**2 - 1)
    slots = [8, 8, 3, 3] if ctr == 3 else [3]*(len(r) + len(u)) + [e*e - 1 for e in r + u]
    s = sum(slots)
    return N, (s*s - sum(t*t for t in slots))//2 + 3


order = sorted(measurable, key=lambda x: size(x)[0])
obj = 3, (2, 2), (2,)
row('configuration', 'place of the object by readout dimension', '13', order.index(obj) + 1)
row('configuration', "the object's readout", '31104', size(obj)[0])
row('configuration', 'a shared qubit, 3R 3R 3U', '46656', size((2, (3, 3), (3,)))[0])
row('configuration', 'its records', '438', size((2, (3, 3), (3,)))[1])
tab = {80: ((2, (2, 3), ()), 2**6*3**2, 102), 79: ((2, (2, 2), ()), 2**8, 57),
       81: ((2, (3, 3), ()), 2**4*3**4*1, 172), 82: ((3, (2, 2), ()), 2**4*3**4, 172),
       83: ((2, (2, 2), (2,)), 2**12, 138), 84: ((2, (2, 2, 2), ()), 2**12, 138),
       85: ((2, (2, 3), (2,)), 2**10*9, 213), 86: ((2, (2, 2), (3,)), 2**10*9, 213),
       87: ((2, (2, 2, 3), ()), 2**10*9, 213), 88: ((2, (3, 3), (2,)), 2**8*81, 313),
       89: ((2, (2, 3), (3,)), 2**8*81, 313), 90: ((2, (2, 3, 3), ()), 2**8*81, 313), 91: (obj, 2**7*3**5, 172),
       92: ((2, (3, 3), (3,)), 2**6*3**6, 438), 93: ((2, (3, 3, 3), ()), 2**6*3**6, 438),
       94: ((3, (2, 2, 2), ()), 2**6*3**6, 172), 95: ((3, (2, 2), (3,)), 2**10*3**4, 172),
       96: ((3, (2, 2), (2, 2)), 2**10*3**6, 172), 97: ((3, (2, 2, 2), (2,)), 2**9*3**7, 172),
       98: ((3, (2, 2, 2, 2), ()), 2**8*3**8, 172), 99: ((3, (2, 2), (2, 3)), 2**13*3**5, 172),
       100: ((3, (2, 2, 2), (3,)), 2**12*3**6, 172), 101: ((3, (2, 2), (3, 3)), 2**16*3**4, 172)}
for l, (x, N, n) in sorted(tab.items()):
    row('configuration', 'Table, readout %s'%(x,), str(N), size(x)[0])
    row('configuration', 'Table, records %s'%(x,), str(n), size(x)[1])
# --- sums of weights: records (n, k)
S0 = 79 + 48*sqrt(2) + 42*sqrt(3) + 3*sqrt(6)
N = 31104
A = lambda s, n=N: n/s
row('why-whole-r', 'the closed form', '137.035999189566155', A(S0))
row('why-whole-r', 'alpha(0)', '0.007297352563662260', S0/N)
row('configuration', 'two (2,2) measurements at a qubit: records', '57', 24 + 30 + 3)
row('configuration', 'their readout dimension', '256', 16*16)
row('configuration', "the electron's network without a measurement at the qubit", '79', 67 + 12)
row('configuration', "the muon's", '1017', 9*(107 + 6))
row('configuration', "the tau's", '3969', chain.LEPTON[2])
row('configuration', 'm_mu/m_e', '166', (1017/79)**2)
own = S0 - 24 - 24*sqrt(2)
row('configuration', 'letters on the link of their measurement', '184.0', A(own))
row('configuration', 'the same without the commutators', '192.4', A(own - 3*sqrt(6)))
for q, pr, f in (('no third link', '5.7', 1), ('one to a qutrit', '365', 64), ('one to a ququart', '685', 120),
                 ('two to qubits', '3289', 576), ('any of three types, their ways added', '1188', 24 + 64 + 120)):
    row('configuration', '1/alpha(0), ' + q, pr, 1296*f/S0)
p = base()
w = p.V_H/p.v
row('configuration', 'v with no third arm, GeV', '0.19', ((36**2 - 16)/67)**2*GEV/w)
row('configuration', 'v with one to a qutrit, TeV', '1.2', ((36**2*81 - 16)/67)**2*GEV/w/1e3)
row('configuration', 'plane alone: records', '57', 6*9 + 3)
row('configuration', 'plane alone: 1/alpha(0)', '79', A(24 + 12*sqrt(3) + 18*sqrt(2) + 3*sqrt(6), 16*16*24))
row('configuration', 'third direction left over: operators', '20', 5*4)
row('configuration', 'records', '76', 16 + 9 + 48 + 3)
row('configuration', '1/alpha(0)', '94', A(33 + 16*sqrt(3) + 24*sqrt(2) + 3*sqrt(6), 20*20*24))
row('configuration', 'tr Q^2 on the direct sum', '-30', -(2*9 + 3*4))
row('joint-state', 'planes carried along: 1/alpha(0) at least', '138.2', A(S0 - 6*(sqrt(3) - sqrt(2))))
row('records-slots', 'two-slot products', '169', 64 + 9 + 96)
row('records-slots', 'odd', '79', (169 - 11)//2)
row('why-exchange-eigenbasis', 'with the three sums', '135.2', A(S0 + 3))
row('why-exchange-eigenbasis', 'with the eight differences at the qutrit', '129.2', A(S0 + 8*sqrt(3)))
row('nine-records', 'outcomes of two measurements that trade places', '136', 16*17//2)
row('nine-records', '36 x 3 + 28', '136', 36*3 + 28)
row('nine-records', 'with a minus sign', '120', 16*15//2)
lo = S0 - (8 + 3)*(sqrt(3) - 1)
row('nine-records', '1/alpha(0) with a minus sign, from', '142', A(lo))
row('nine-records', 'to (the commutators once)', '145', A(lo - 3*(sqrt(6) - 1)))
row('nine-records', 'ways for an order', '18', 3*6)
row('nine-records', '36 with four ways: 1/alpha(0)', '131.4', A(S0 + 36*(2 - sqrt(3))))
red = chain.PROTON/(2871/67)**2
row('nine-records', 'm_p/m_e', '2274', (9*(319 + 36)/67)**2*red)
row('nine-records', 'ways', '144', 36*4)
row('nine-records', 'm_p/m_e if the two powers were alike', '918', chain.PROTON/2)
allw = 64*2 + 96*sqrt(2) + 9*sqrt(3) + 3*sqrt(6)
row('nine-records', 'the exchange only sorts', '108.5', A(allw))
row('nine-records', 'the 51 have no state', '176.8', A(S0 - 51))
s6 = S0 - 6*(sqrt(3) - sqrt(2))
row('nine-records', 'the six at the qubits', '138.20', A(s6))
row('nine-records', 'm_p/m_e', '1767.7', (9*313/67)**2*red)
row('nine-records', 'and the commutators too', '139.03', A(s6 - 3*(sqrt(6) - 2)))
row('nine-records', 'm_p/m_e', '1700.6', (9*307/67)**2*red)
row('nine-records', 'trace', '319', 79 + 2*48 + 3*42 + 6*3)
row('count-by-traces', 'tr X', '82', -11 + 96 - 3)
row('count-by-traces', 'tr Y', '70', 73 - 3)
row('count-by-traces', 'tr XY', '-8', -11 + 3)
for x, y, n in ((1, 1, 79), (1, -1, 48), (-1, 1, 42), (-1, -1, 3)):
    row('count-by-traces', 'eigenspace %d %d'%(x, y), str(n), (172 + 82*x + 70*y - 8*x*y)/4)
row('closed-form', 'the 51 no records: 1/alpha(0)', '176.75', A(S0 - 51))
row('closed-form', 'm_p/m_e', '1296', (9*268/67)**2*red)
row('closed-form', 'm_c/m_s with 58 of 121', '12.3', our('m_c/m_s')*(58/121)/(79/172))
row('closed-form', 'light passes for the opposite too', '115.4', A(73*sqrt(3) + 96*sqrt(2) + 3*sqrt(6)))
# --- the comparison
a = AINV
row('alpha-comparison', 'over CODATA 2022, errors', '0.6', (a - 137.035999177)/21e-9)
row('alpha-comparison', 'electron moment', '1.6', (a - 137.035999166)/15e-9)
row('alpha-comparison', 'the same, 1e-8 %', '2', (a/137.035999166 - 1)*1e10)
row('alpha-comparison', 'rubidium', '-1.5', (a - 137.035999206)/11e-9)
row('alpha-comparison', 'the same, 1e-8 %', '-1', (a/137.035999206 - 1)*1e10)
row('alpha-comparison', 'cesium', '5.3', (a - 137.035999046)/27e-9)
row('alpha-comparison', 'the same, 1e-7 %', '1', (a/137.035999046 - 1)*1e9)
prot = lambda x: (2871/67)**2*(1 - x**3)*(1 - x**3 - x*x*(1 - x)/3)
f = lambda m: 1/brentq(lambda x: prot(x) - m, 0.005, 0.009, xtol=1e-16)
v = f(1836.152673426)
e = abs(f(1836.152673426 + 3.2e-8) - v)
row('alpha-comparison', '1/alpha from m_p/m_e', '137.035977', v)
row('alpha-comparison', 'its error', '0.000064', e)
row('strength-reasoned', 'the measured strength over the chance, less one, 1e-7', '-2',
    (v/137.035999177 - 1)*1e7)
row('strength-reasoned', 'error, 1e-7', '5', e/137.036*1e7)
row('strength-reasoned', 'kappa, less one, 1e-7', '2', (137.035999177/v - 1)*1e7)
row('strength-reasoned', 'c from the measured strength, less one, 1e-10', '0.9', (a/137.035999177 - 1)*1e10)
row('strength-reasoned', 'error', '1.5', 21e-9/137.036*1e10)
for l, q, pr, x in (('definitional-identification', 'light passes no ways', '180.8', N/172),
                    ('definitional-identification', 'there and back', '97.5', N/319),
                    ('strength-place', 'two passages, 1 in', '18779', a*a),
                    ('strength-place', 'four pairs of docks', '34.3', a/4),
                    ('strength-place', 'the count at one link', '169', 2*a - p.at_Ma[0]),
                    ('strength-reasoned', 'kappa = 2/pi', '87.2', a*2/pi),
                    ('strength-reasoned', 'half as often', '274', 2*a),
                    ('strength-reasoned', 'a clock', '174', a*4/pi),
                    ('strength-reasoned', 'two bits to a swap', '193.8', a*sqrt(2)),
                    ('strength-reasoned', 'the halves distinguished', '68.5', a/2),
                    ('strength-rivals', 'e^2', '1722', 4*pi*a), ('strength-rivals', 'flux', '861', 2*pi*a),
                    ('strength-rivals', 'clock', '174', 4*a/pi), ('strength-rivals', 'rapidity', '87.2', 2*a/pi),
                    ('strength-rivals', 'alpha/pi', '43.6', a/pi),
                    ('strength-rivals', 'a cycle', '21.8', a/2/pi), ('strength-rivals', 'alpha/3', '45.7', a/3),
                    ('strength-rivals', "the spin's qubit", '111.9', a*sqrt(2/3)),
                    ('strength-rivals', 'the square', '11.7', sqrt(a)),
                    ('strength-rivals', 'the sign for certain', '8.3', 1/sqrt(2/a - 1/a**2)),
                    ('strength-rivals', 'what light records in one crossing', '274.07', 2/asin(1/a)),
                    ('strength-rivals', 'back beside not', '136.036', a - 1),
                    ('strength-rivals', 'sine', '137.0348', 1/asin(1/a)),
                    ('strength-rivals', 'tangent', '137.0384', 1/atan(1/a)),
                    ('strength-rivals', 'two light bodies', '137.0369', a*(1 + 1/a**2/8)),
                    ('share-count', 'at one bit', '104.64', p.at_Ma[0]),
                    ('share-count', 'the object itself', '137.04', a),
                    ('share-count', 'every order recorded', '162.8', N/191)):
    row(l, q, pr, x)
P_ = lambda f: 79*f(1) + 48*f(sqrt(2)) + 42*f(sqrt(3)) + 3*f(sqrt(6))
row('definitional-identification', 'each photon whole, 1/alpha(0)', '197.8', N/P_(sin))
row('definitional-identification', 'the phase lost within', '240', N/P_(lambda x: 1 - cos(x)), within=5)
row('sure-link', 'one photon at a time, a helium ion, %', '1.4', 100*(1 - 1/(1 + AL)**2))
H = lambda x: 1 + (1 + x)/2*log((1 + x)/2, 2) + (1 - x)/2*log((1 - x)/2, 2)
row('strength-rivals', 'the bits of the docks', '9.95', 1/brentq(lambda x: H(x) - 1/a, 0.01, 0.5))
row('strength-rivals', 'the closest, 1e4 errors', '4', 1/a/8/21e-9/1e4)
slope = 53/(12*pi)
row('strength-rivals', 'at 274, e-folds', '49', a/2/slope)
row('strength-rivals', 'gravity weaker, power of ten', '42', a/slope/log(10))
row('strength-rivals', 'at 1722, e-folds', '560', (4*pi*a - a)/2/slope, within=5)
L = log(MA/GEV)
row('share-count', "the electron's pairs", '10.8', 2/3/pi*L)
row('share-count', "the muon's", '9.7', 2/3/pi*(L - log(chain.MUON)))
row('share-count', "the tau's", '9.1', 2/3/pi*(L - log(p.m_tau)))
row('share-count', 'the difference', '1.13', 4/3/pi*log(963/67))
# the count taken at the bit scale: the same strength at M_a, so 1/alpha(0) near 169
a0 = 1/(2*a - p.at_Ma[0])
dressed = a0/(1 - chain.electron_pairs(chain.MUON)*a0/AL)
sh = (chain.LEPTON[1]/chain.LEPTON[0])**2*(exp(3/8/pi*dressed) - exp(3/8/pi*chain.ALPHA_EFF_MU))
row('alpha-comparison', "the muon's mass low by, 1e3 errors", '7.6', -sh/4.6e-6/1e3)
row('read-letters-graded-support', 'eight more records at the qutrit', '132.4', A(S0 + 8))
row('read-letters-graded-support', 'each at sqrt3', '129.2', A(S0 + 8*sqrt(3)))
row('sure-link', 'hydrogen, one electron in 137, keV', '3.7', AL*510.99895)
row('sure-link', 'hydrogen, eV', '13.6', AL**2/2*510998.95)

row('nine-records', 'the way without an interchange as one more', '117.1', A(51 + 28*sqrt(2) + 48*sqrt(3) + 42*2 + 3*sqrt(7)))
row('nine-records', 'the same for the 28 odd ones alone', '130.4', A(S0 + 28*(sqrt(2) - 1)))
close()
