"""Secs. S1, S4, S6, and S11, the alternatives for the neutrinos: chi-squared of the matrix of eq:csd3 with one
factor changed.

The data are two global fits by their published ranges, without correlations: Bari 2026.a, and NuFIT 6.1, whose
angles and delta are those that arXiv:2608.19691 quotes. A row allows 6% on a chi-squared, and more where the text
says some or about.
"""
from math import degrees, log, pi, sqrt

import numpy as np
from scipy.optimize import minimize, minimize_scalar

from ledger import close, row
from rules import LMEV, look, neutrinos, P


def rng(x, k, up, dn):
    s = 1 if x >= k else -1
    z = [abs(v - k) for v in (up if s > 0 else dn)]
    d = abs(x - k)
    return s*(np.interp(d, [0] + z, [0, 1, 2, 3]) if d <= z[2] else 3 + (d - z[2])/(z[2] - z[1]))


el = lambda x, k, u, d: (x - k)/(u if x > k else d)


def bari(o):
    return [el(o['D21'], 7.465, 0.072, 0.080), el(o['D31'], 2.5094, 0.0133, 0.0135),
            el(o['s12'], 0.3047, 0.0056, 0.0054), el(o['s13'], 0.02218, 0.00055, 0.00055),
            rng(o['s23'], 0.4908, (0.5383, 0.5594, 0.5735), (0.4703, 0.4557, 0.4439)),
            rng(o['delta'], 213.5, (241.7, 296.5, 351.2), (189.4, 165.6, 142.2))]


def nufit(o):
    return [el(o['D21'], 7.537, 0.094, 0.10), el(o['D31'], 2.511, 0.021, 0.020),
            el(o['s12'], 0.3088, 0.0067, 0.0066), el(o['s13'], 0.02248, 0.00055, 0.00059),
            el(o['s23'], 0.470, 0.017, 0.014), el(o['delta'], 212, 26, 36)]


def chi(o, D):
    return sum(x*x for x in D(o))


def best(D, free=(), start=None, **k):
    """least chi-squared with the scale free, and what else is named."""
    f = lambda x: chi(neutrinos(L=LMEV*x[0], **{**k, **{n: y*s for n, y, s in zip(free, x[1:], scale)}}), D)
    scale = [dict(k=P.kappa, eta=2*pi/3, closed=1/8)[n] for n in free]
    r = min((minimize(f, [s] + (start or [1.0]*len(free)), method='Nelder-Mead',
                      options=dict(xatol=1e-7, fatol=1e-7, maxiter=8000)) for s in (0.8, 0.9, 1, 1.1, 1.3)),
            key=lambda r: r.fun)
    return r.fun, [r.x[0]] + [y*s for y, s in zip(r.x[1:], scale)]


K = P.kappa
T = 0.06
B = lambda *a, **k: best(bari, *a, **k)[0]
N = lambda *a, **k: best(nufit, *a, **k)[0]
row('tie-network', 'ours against NuFIT 6.1', '5.27', N(), some=T)
row('record-principle-proofs', 'ours against NuFIT 6.1', '5.27', N(), some=T)
row('tie-network', "the square's class, kappa = 2/27, the handedness free", '239.7',
    N(('eta',), k=K*(2/27)/(8/81), closed=0), some=T)
row('record-principle-proofs', 'no handedness, eta = 0, NuFIT 6.1', '4241', N(eta=0, closed=0), some=T)
row('ring-where-records-lie', 'no handedness', '4241', N(eta=0, closed=0), some=T)
row('ring-from-charge', 'no handedness', '4241', N(eta=0, closed=0), some=T)
row('thirty', 'the ring passed, kappa = 8/9 (above 10^4), lg', '4', log(B(k=K*9))/log(10), some=0.5)
row('fixed-unfixed', "without the ring's closed state, the table 18, value by value 13", '13',
    chi(neutrinos(closed=0), bari), some=T)
row('ring-where-records-lie', 'the open rings at 9/81 (above 400): the least', '400', B(k=K*9/8), some=0.5)
row('ring-where-records-lie', 'the corners weigh the turns, the closed ring 1/12, with the handedness', '48',
    B(k=K*(11/12)/(8/9), closed=1/11), some=0.10)
f, x = best(nufit, ('eta',), k=K*9/8, closed=0)
row('ring-where-records-lie', 'kappa = 1/9, every eta, NuFIT 6.1', '79.6', f)
o = neutrinos(L=LMEV*x[0], k=K*9/8, closed=0, eta=x[1])
row('ring-where-records-lie', 'its theta_13 (sigma)', '+8.2', nufit(o)[3], some=T)
f, x = best(nufit, ('k', 'eta'))
row('ring-where-records-lie', 'kappa_eff with both free, NuFIT 6.1', '0.1026', x[1])
row('ring-where-records-lie', 'eta with both free', '119.6', degrees(x[2]))
row('ring-where-records-lie', 'for every number that (iii) allows (above 6000)', '6000', B(eta=0), some=0.1)
row('ring-where-records-lie', 'open rings 6/7', '30', B(k=K*(6/7)/(8/9), closed=1/6), some=0.1)
for nm, D in (('Bari', bari), ('NuFIT 6.1', nufit)):
    f, x = best(D, ('k', 'eta'))
row('ring-where-records-lie', 'v = (1,1,1) (above 2 x 10^4), lg', '4.3', log(B(v=(1, 1, 1)))/log(10), some=0.15)
g = lambda z: B(v=(1, 1, z))
r = minimize_scalar(g, bounds=(2.9, 3.1), method='bounded')
h = 0.01
row('ring-where-records-lie', 'the 3 set free', '2.995', r.x, some=0.002)
row('ring-where-records-lie', 'its error, in 0.001', '9', 1e3/sqrt((g(r.x + h) + g(r.x - h) - 2*r.fun)/h/h/2),
    some=0.25)
row('ring-where-records-lie', 'the open states with a minus and half (above 3000)', '3000',
    B(k=-K/2, eta=0, closed=-1/4), some=0.25)
row('ring-where-records-lie', 'a phase of 60 degrees', '4800', B(eta=pi/3), some=T)
row('ring-where-records-lie', 'the mean -1/2, no handedness', '3500', B(k=-K/2, eta=0, closed=-1/4), some=0.1)
row('ring-where-records-lie', "the leg's share, a third, closes the ring", '3400',
    B(k=K*2/3, closed=(1/8 + 1/3)*1.5), some=T)
row('ring-where-records-lie', 'the step as often on as back', '3500', B(k=-K/2, eta=0, closed=-1/4), some=0.1)
o = neutrinos(closed=0)
row('ring-where-records-lie', 'm_1 without the closed state', '0.0', o['m'][0])
row('ring-where-records-lie', 'the sum', '58.7', o['total'])
row('ring-where-records-lie', 'm_bb', '2.72', o['bb'])
row('ring-where-records-lie', 'sin^2 theta_12', '0.3175', o['s12'])
row('ring-where-records-lie', 'sin^2 theta_13', '0.0232', o['s13'])
row('ring-where-records-lie', 'the ratio', '0.0303', o['ratio'])
row('ring-where-records-lie', 'Bari, value by value, without', '13', chi(o, bari), some=T)
row('ring-where-records-lie', 'NuFIT 6.1, without', '9', chi(o, nufit), some=T)
q = neutrinos()
row('ring-where-records-lie', 'Bari, value by value, with', '5', chi(q, bari), some=0.12)
row('ring-where-records-lie', 'NuFIT 6.1, with', '5', chi(q, nufit), some=0.1)
n7 = lambda o: 0
row('ring-where-records-lie', 'the Valencia fit, sin^2 theta_23 below (1 sigma error)', '2.4',
    (0.546 - q['s23'])/0.024)
row('ring-where-records-lie', 'the same (%)', '11', 100*(1 - q['s23']/0.546))
row('ring-where-records-lie', 'delta above it (1 sigma)', '3.2', (q['delta'] - 194)/22)
row('ring-where-records-lie', 'the closed state with the phase of the open ones', '32',
    chi(neutrinos(closed=np.exp(2j*pi/3)/8), bari), some=0.1)
row('ring-where-records-lie', 'by (1,1,3) (above 400)', '400', chi(neutrinos(w=(1, 1, 3)), bari), some=0.5)
row('ring-where-records-lie', 'by (1,1,1), the table 17', '17', chi(neutrinos(w=(1, 1, 1)), bari), some=0.2)
g = lambda z: B(w=(1, 1, z))
r = minimize_scalar(g, bounds=(-0.2, 1), method='bounded')
h = 0.05
e = 1/sqrt((g(r.x + h) + g(r.x - h) - 2*r.fun)/h/h/2)
row('ring-where-records-lie', 'the number of ways at the hub', '0.4', r.x, some=0.3)
row('ring-where-records-lie', 'its error', '0.2', e, some=0.35)
row('ring-where-records-lie', 'triples drawn alike, 384/417', '60', B(k=K*(384/417)/(8/9), closed=33/384),
    some=0.15)
row('ring-where-records-lie', 'the share 384/417 against 8/9 (%)', '3.6', 100*(384/417/(8/9) - 1))
v, e3 = np.array((1, 1, 3.0)), np.exp(1j*pi/3*np.array((1, 1, -1)))
m = np.outer((0, 1, 1), (0, 1, 1)) + K*(np.outer(e3*v, e3*v) + np.outer((1, 1, 0), (1, 1, 0))/8)
row('one-hand', 'rings of unlike handedness on the neutral muon and tau networks, NuFIT 6.1', '6799',
    min(minimize_scalar(lambda x: chi(look(m, LMEV*x), nufit), bounds=b, method='bounded').fun
        for b in ((0.4, 0.8), (0.7, 1.2), (1, 2))), some=0.01)
row('histories-their-records', 'the same, in the convention of the paper', '8.87', chi(o, nufit), some=T)
q96 = neutrinos(eta=-2*pi/3)
row('one-orientation', 'delta the other way', '96', q96['delta'])
row('one-rule-principles', 'the other way, Bari 2026.a', '20', chi(q96, bari) - chi(q, bari), some=0.15)
row('sketch-known', 'the other way, Bari 2026.a', '20', chi(q96, bari) - chi(q, bari), some=0.15)


def sym(o):
    return [(o['D21'] - 7.537)/0.097, (o['D31'] - 2.511)/0.0205, (o['s12'] - 0.3088)/0.00665,
            (o['s13'] - 0.02248)/0.00057, (o['s23'] - 0.470)/0.0155, (o['delta'] - 212)/32.5]


row('histories-their-records', 'the same, each error made symmetric', '7.62', chi(neutrinos(closed=0), sym),
    some=T)
row('ring-where-records-lie', 'sigma of the 0.4 ways from none, by the whole table', '1.6', sqrt(5.3 - 2.83),
    note='5.3 and 2.83 are the least chi-squared of the global table at none and at 0.4')
close()
