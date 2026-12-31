"""Secs. S29 and S30 (p:holes-no-gravitons, p:horizon-acts): the powers of a black hole that does not spin, from the
wave equations of massless fields, and the entropy of its light. M = G = hbar = c = 1.
"""
import math

import numpy as np
from scipy.integrate import solve_ivp

from ledger import close, row


pi = math.pi
NODES = 40


def gamma(kind, l, w):
    """the chance that a quantum of the frequency w gets away; for a fermion, l is kappa"""
    def V(r):
        f = 1 - 2/r
        if kind == 'fermion':
            W = math.sqrt(f)*l/r
            return W*W + f*(l/(r*r)*(1/r/math.sqrt(f) - math.sqrt(f)))
        return f*(l*(l + 1)/r**2 + {'scalar': 2, 'photon': 0, 'graviton': -6}[kind]/r**3)
    # in x = ln(r - 2): dr*/dx = r
    f_ = lambda x, y: [math.exp(x)*0 + (2 + math.exp(x))*y[1],
                       (2 + math.exp(x))*(V(2 + math.exp(x)) - w*w)*y[0]]
    x0, x1 = -26.0 if kind != 'fermion' else -34.0, math.log(max(60/w, 400))
    s = solve_ivp(f_, (x0, x1), [1.0 + 0j, -1j*w], rtol=1e-8, atol=1e-11, method='DOP853')
    u, v = s.y[:, -1]
    r = 2 + math.exp(x1)
    k = math.sqrt(w*w - V(r))
    a = (u*math.sqrt(k) + 1j*v/math.sqrt(k))/2
    return min(1.0, w/abs(a)**2)


def power(kind, ls, states):
    """the power, and the entropy that it carries, over all states"""
    z, wt = np.polynomial.legendre.leggauss(NODES)
    hi = {'scalar': 0.75, 'fermion': 0.85, 'photon': 0.95, 'graviton': 1.25}[kind]
    P = S = 0.0
    for l in ls:
        g = 2*l if kind == 'fermion' else 2*l + 1
        for x, q in zip(z, wt):
            w = hi*(x + 1)/2
            q = q*hi/2
            e = math.exp(8*pi*w)
            G = gamma(kind, l, w)
            if kind == 'fermion':
                n = G/(e + 1)
                h = -n*math.log(n) - (1 - n)*math.log(1 - n)
            else:
                n = G/(e - 1)
                h = (1 + n)*math.log(1 + n) - n*math.log(n)
            P += states*g*q*w*n/2/pi
            S += states*g*q*h/2/pi
    return P, S


r = {k: power(k, *a) for k, a in dict(scalar=((0, 1, 2), 1), fermion=((1, 2, 3), 2), photon=((1, 2, 3), 2),
                                      graviton=((2, 3, 4), 2)).items()}
for k, p, t in (('scalar', '7.44e-5', 'real scalar'), ('fermion', '8.18e-5', 'neutrino, two states'),
                ('photon', '3.36e-5', 'photon'), ('graviton', '3.84e-6', 'gravitons')):
    row('holes-no-gravitons', f'power, {t}', p, r[k][0], note='G^2 M^2 P')
row('holes-no-gravitons', 'power of the photon alone', '3.364e-5', r['photon'][0], within=2)
q = lambda ks: sum(r[k][1] for k in ks)/sum(r[k][0] for k in ks)/8/pi
row('horizon-acts', "entropy of the photons for each bit that the horizon loses", '1.50', q(['photon']))
row('horizon-acts', 'the same with gravitons', '1.485', q(['photon', 'graviton']))
close()
