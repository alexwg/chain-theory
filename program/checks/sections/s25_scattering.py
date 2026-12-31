"""Sec. S25, Scattering: hadrons in e+ e-, positronium's swaps, two photons and two docks, the numbers of
a turned line.
"""
import math
from itertools import permutations, product

import numpy as np
from scipy import integrate
from scipy.optimize import brentq

from ours import AL, GEV, HBAR, HBARC, MEEV, MMU, MTAU, OWN
from ledger import close, row


pi = math.pi
row('crossed-chances', 'mean of (1+cos)^2/4', '0.3333', integrate.quad(lambda c: (1 + c)**2/4, -1, 1)[0]/2)
row('three-readings', "Thomson's rate, barn", '0.665', 8*pi/3*(AL*HBARC/(MEEV/1e6))**2*1e-2)
# alpha_s at four loops
Z3 = 1.2020569031595942


def beta(nf):
    b0 = 11 - 2*nf/3
    b1 = 102 - 38*nf/3
    b2 = 2857/2 - 5033*nf/18 + 325*nf*nf/54
    b3 = 149753/6 + 3564*Z3 - (1078361/162 + 6508*Z3/27)*nf + (50065/162 + 6472*Z3/81)*nf**2 + 1093*nf**3/729
    return [b/4**(i + 1) for i, b in enumerate((b0, b1, b2, b3))]


def run(a, m0, m1, nf):
    b = beta(nf)
    f = lambda t, y: [-2*y[0]**2*(b[0] + b[1]*y[0] + b[2]*y[0]**2 + b[3]*y[0]**3)]
    return integrate.solve_ivp(f, [0, math.log(m1/m0)], [a], rtol=1e-11, atol=1e-13).y[0, -1]


# through a threshold at m(m)
def down(a, nl):
    c2 = 11/72
    c3 = 564731/124416 - 82043/27648*Z3 - 2633/31104*nl
    return a*(1 + c2*a*a + c3*a**3)


als = OWN['alpha_s']
mb, mc = OWN['mb']*GEV, OWN['mc']*GEV
a4 = down(run(als/pi, OWN['MZ']*GEV, mb, 5), 4)


def Rh(E, nf, a):
    q2, q1 = {4: (10/9, 4/9), 3: (2/3, 0)}[nf]
    r3 = -6.63694 - 1.20013*nf - 0.005178*nf**2
    r4 = -156.608 + 18.7748*nf - 0.797434*nf**2 + 0.0215161*nf**3
    return 3*q2*(1 + a + (1.98571 - 0.115295*nf)*a*a + r3*a**3 + r4*a**4) + q1*(-1.2395*a**3
            + (-17.8277 + 0.57489*nf)*a**4)


Es = [6.964, 7.380, 8.380, 9.432, 9.996, 10.330, 10.538]
pr = '3.546 3.543 3.536 3.530 3.527 3.525 3.525'.split()
dt = [3.597, 3.550, 3.576, 3.510, 3.497, 3.491, 3.591]
aa = [run(a4, mb, E, 4) for E in Es]
R7 = [Rh(E, 4, a) for E, a in zip(Es, aa)]
row('hadron-rate', 'alpha_s at 6.964 GeV', '0.195', aa[0]*pi)
row('hadron-rate', 'alpha_s at 10.538 GeV', '0.175', aa[-1]*pi)
for E, p, r in zip(Es, pr, R7):
    row('hadron-rate', f'R at {E}', p, r)
row('hadron-rate', 'gluons seen at, sigma', '3.5', (3.549 - 3.3333)/0.062)
row('hadron-rate', 'R without gluons', '3.333', 10/3)
# CLEO, Table VII
own = np.array([math.hypot(a, b) for a, b in ((0.033, 0.020), (0.019, 0.020), (0.024, 0.025), (0.005, 0.037),
                                              (0.004, 0.043), (0.006, 0.055), (0.003, 0.049))])
com = np.array([0.057, 0.058, 0.058, 0.066, 0.064, 0.058, 0.067])
wt = own**(-2)/sum(own**(-2))
row('hadron-rate', "mean of CLEO's seven", '3.549', wt@dt)
row('hadron-rate', 'its error', '0.062', math.hypot(sum(own**(-2))**(-0.5), wt@com))
row('hadron-rate', 'our mean', '3.536', wt@R7)
Cv = np.diag(own**2) + np.outer(com, com)
dv = np.array(dt) - R7
row('hadron-rate', 'chi-squared of the seven', '5.4', dv@np.linalg.solve(Cv, dv))
row('L sec:scattering', 'below CLEO by, sigma', '0.2', (wt@dt - wt@R7)/0.062)
row('L sec:scattering', 'the same, percent', '0.37%', 1 - wt@R7/(wt@dt))


def need(R):
    return brentq(lambda s: wt@[Rh(E, 4, run(down(run(s/pi, 91.19, mb, 5), 4), mb, E, 4)) for E in Es] - R,
                  0.07, 0.16)


row('hadron-rate', 'alpha_s(M_Z) asked for', '0.12', need(3.549))
row('hadron-rate', 'its error', '0.02', (need(3.549 + 0.062) - need(3.549 - 0.062))/2, within=0.8)
a3 = down(run(a4, mb, mc, 4), 3)
k3 = [Rh(E, 3, run(a3, mc, E, 3)) for E in (3.1, 3.7)]
row('hadron-rate', 'R, three flavors, 3.1 GeV', '2.16', k3[0])
row('hadron-rate', 'R, three flavors, 3.7 GeV', '2.15', k3[1])
# orthopositronium: the propagator's two terms
g0 = np.diag([1, 1, -1, -1]).astype(complex)
s_ = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]).astype(complex)]
gm = [g0] + [np.block([[np.zeros((2, 2)), s], [-s, np.zeros((2, 2))]]) for s in s_]
g5 = 1j*gm[0]@gm[1]@gm[2]@gm[3]
sl = lambda v: v[0]*gm[0] - v[1]*gm[1] - v[2]*gm[2] - v[3]*gm[3]


def ortho(term, n=24):
    """rate of the triplet into three photons, with the mass term, the momentum term, or both"""
    x, w = np.polynomial.legendre.leggauss(n)
    x = (x + 1)/2
    w = w/2
    tot = 0
    P_ = np.array([1, 0, 0, 0.0])
    Pi = [(np.eye(4) + g0)/2@-gm[i] for i in (1, 2, 3)]
    for i in range(n):
        for j in range(n):
            x1 = x[i]
            x2 = 1 - x1*x[j]
            J = x1*w[i]*w[j]
            x3 = 2 - x1 - x2
            c12 = 1 - 2*(x1 + x2 - 1)/(x1*x2)
            s12 = math.sqrt(max(1 - c12*c12, 0))
            k = [x1*np.array([1, 0, 0, 1.0]), x2*np.array([1, s12, 0, c12])]
            k.append(np.array([2, 0, 0, 0.0]) - k[0] - k[1])
            e = []
            for q in k:
                v = q[1:]/q[0]
                e.append([np.array([0, 0, 1.0, 0]), np.array([0, *np.cross(v, [0, 1.0, 0])])])
            am = np.zeros((3, 2, 2, 2), complex)
            for o in permutations(range(3)):
                q1, q3 = P_ - k[o[0]], k[o[2]] - P_
                S = [(m_*np.eye(4)*(term != 'p') + sl(q)*(term != 'm'))/(q[0]**2 - q[1:]@q[1:] - 1)
                     for q, m_ in ((q1, 1), (q3, 1))]
                E = [[sl(z) for z in ee] for ee in e]
                for h in product((0, 1), repeat=3):
                    M = E[o[2]][h[o[2]]]@S[1]@E[o[1]][h[o[1]]]@S[0]@E[o[0]][h[o[0]]]
                    for t in range(3):
                        am[(t,) + h] += np.trace(M@Pi[t])
            tot += J*(abs(am)**2).sum()
    return tot


r = {t: ortho(t) for t in ('both', 'm', 'p')}
W = 2*(pi**2 - 9)/9/pi*AL**6*MEEV/HBAR/1e6
row('two-readings', "orthopositronium's leading rate, 1/us", '7.2112', W)
v = sorted((r['m']/r['both']*W, r['p']/r['both']*W))
row('line-between-acts', 'the momentum term alone', '3.45', v[0])
n_ = [ortho('m', n)/r['both']*W for n in (12, 24, 48)]


# two photons at two docks: the mass term's share
def share(be, c):
    E = 1/math.sqrt(1 - be*be)
    p = E*be
    s = math.sqrt(1 - c*c)
    p1 = np.array([E, p*s, 0, p*c])
    k1, k2 = np.array([E, 0, 0, E]), np.array([E, 0, 0, -E])
    p2 = k1 + k2 - p1
    L, R_ = (np.eye(4) - g5)/2, (np.eye(4) + g5)/2
    out = [0, 0]
    U1, U2 = sl(p1) + np.eye(4), sl(p2) - np.eye(4)
    d = lambda q: q[0]**2 - q[1:]@q[1:]
    for a in (1, 2):
        for b in (1, 2):
            e1, e2 = -gm[a], -gm[b]
            q, t = p1 - k1, p1 - k2
            Mm = e1@e2/(d(q) - 1) + e2@e1/(d(t) - 1)
            Mp = e1@sl(q)@e2/(d(q) - 1) + e2@sl(t)@e1/(d(t) - 1)
            for i, M in enumerate((Mm + Mp, Mm)):
                Mb = g0@M.conj().T@g0
                out[i] += np.trace(U1@M@U2@Mb).real
    return out


def ratio(be):
    x, w = np.polynomial.legendre.leggauss(60)
    q = np.array([share(be, c) for c in x])
    return w@q[:, 1]/(w@q[:, 0])


bs = np.linspace(0.02, 0.9995, 60)
rt = [ratio(b) for b in bs]
pt = max(share(b, c)[1]/share(b, c)[0] for b in np.linspace(0.05, 0.999, 25)
         for c in np.linspace(-0.99, 0.99, 41))
row('turned-line', 'largest share of one photon at each dock, whole rate', '0.29', max(rt),
    note='at any energy; largest share at one angle %.3f'%pt)
row('turned-line', 'ways between the electron and the muon', '922880', 963**2 - 67**2)
row('turned-line', 'a way, eV', '114', MEEV/67**2)
row('turned-line', 'threshold at iron', '2.00002', 2*(1 + 1/(55.845*1822.888)))
da = sum(AL/3/pi*(2*math.log(OWN['MZ']/m) - 5/3) for m in (1, MMU, MTAU))
row('turned-line', 'running by three leptons, one loop', '0.0314', da)
s2 = OWN['s2']
row('turned-line', 'share of an electron against a neutrino at the Z', '0.5', 4*((0.5 - s2)**2 + s2**2))
row('turned-line', 'a quarter of the width, MeV', '125', 500.5/4)
row('turned-line', 'a ring without a hub, keV', '83', 27**2*MEEV/67**2/1e3)
row('what-body-closes', "own antiparticle's, random interiors", '0.049', 0.5*2/(4*5), within=1.1,
    note='exact mean 0.05')
row('what-body-closes', "another's", '0.025', 0.5*(1/4 - 0.1)/3)
row('what-body-closes', 'equal case', '0.125', 0.5*0.25)
close()
