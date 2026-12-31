"""scheme_runs: one factor h before the four constants by which DR-bar differs from MS-bar at the bit scale (h = 0 is
MS-bar, h = 1 is DR-bar), against both lists, and the bit scale from M_Z/v and the top.
"""
from math import exp, log, pi, sqrt

import numpy as np

from ours import base, C, chain, GEV, pub


p = base()
OWN = C.center_of(p)
L, LC = dict(C.LATEST), list(C.LATEST_CORR)
Z = dict(h=0.0)
M0, N0 = chain.Point.miss, chain.solve
OE = C.uncertainty()


def data(k, ch):
    return C.PUBLISHED[k][:2] + tuple(ch[k]) + C.PUBLISHED[k][5:] if ch and ch.get(k) else C.PUBLISHED[k]


keep = {n: [k for k in C.COUNTED if OE[k] <= C.sigma(data(k, ch), OWN[k])]
        for n, ch in (('latest', L), ('published', None))}


def total(o, n):
    ch, co = (L, LC) if n == 'latest' else (None, None)
    return C.chi2_of(o, ch, co, tuple(k for k in C.PUBLISHED if k not in keep[n]))['chi2']


def miss(self, x, *a):
    f, y = M0(self, x, *a)
    inv, invs, s2a, e = self.at_Ma
    h, gY = Z['h'], 0.6*e[0]
    f = np.array(f, float)
    f[0] += h*(3*e[1]**2 + 2*e[1]*gY + gY**2)/128/pi**2*1e2
    f[1] -= h/12/pi/inv
    f[2] -= h/6/pi/50
    return f, y


def solve(s):
    n, e = N0(s), s.at_Ma[3]
    return dict(n, **chain.neutrino_mixing(n['scale']*(1 - Z['h']*(5*e[1] + 3*0.6*e[0])/64/pi**2), n['kappa']))


chain.Point.miss, chain.solve = miss, solve
Q = {}


def at(h, **k):
    Z['h'] = h
    q = chain.Point(near=p, **k)
    Z['h'] = 0.0
    return q


T = {h: (lambda o: [total(o, 'latest'), total(o, 'published')])(C.center_of(at(h))) for h in (0.0, 0.5, 1.0)}
for i, n in enumerate(('latest', 'published')):
    a, b, d = (T[h][i] for h in (0.0, 0.5, 1.0))
    q = (a + d - 2*b)/0.5
    g = d - a - q
    Q[n] = [-g/2/q, 1/sqrt(q), d - a]
q = at(1.0)
q = at(1.0, shift=dict(quark=1e-3*(125.086 - q.Mh*GEV)/0.32885))
Q['held'] = [q.MW*GEV, q.Mt*GEV, q.quark_mass('s', pub.TWO_GEV/q.flow())/p.quark_mass('s',
        pub.TWO_GEV/p.flow())*92.68598, q.Mh*GEV]
r = lambda q: q.MZ/q.v
want = 91.1880/246.21965
for top in (172.356, 172.60):
    P_ = lambda Ma, dh=0.0: chain.Point(Ma=Ma, near=p, top=top/GEV, shift=dict(hadrons=dh))
    a, z, h = P_(p.Ma), P_(p.Ma*1.02), P_(p.Ma, -1e-4)
    sl, sh = (r(z)/r(a) - 1)/log(1.02), (r(h)/r(a) - 1)/-1e-4
    Q['top %.2f'%top] = {n: exp((want/r(a) - 1 - sh*(x - p.dhad))/sl)
                          for n, x in (('own', p.dhad), ('lattice', 0.02780), ('e+e-', 0.027576))}
    Q['top %.2f'%top]['share asked'] = p.dhad + (want/r(a) - 1)/sh
chain.Point.miss, chain.solve = M0, N0
H = Q
