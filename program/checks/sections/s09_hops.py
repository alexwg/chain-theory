"""Sec. S9 (Fields): the averaged sums over hops on a sprinkling, from the transform of their kernels in units of the
spacing of the records, and small exact sums of Secs. S2, S4, S7, and S9.
"""
import itertools
from math import exp, log, pi, sqrt

import numpy as np
from scipy.optimize import brentq
from scipy.special import kv

from ledger import close, row, same
from ours import AINV, chain, PROTON
from rules import MU_E, O, P


X, WX = np.polynomial.legendre.leggauss(400)
TAU = 2.6*(1 + X)
WT = 2.6*WX
NB = pi*TAU**4/24
# the kernels of a carrier and of a dock
hc = lambda P: P(NB)*np.exp(-NB)/(2*pi*sqrt(6))
hd = lambda Q: TAU**2/24*Q(NB)*np.exp(-NB)


def Phi(z, h):
    """the transform of a hop at z = q^2, cut along the negative axis."""
    k = np.sqrt(complex(z))
    return 4*pi/k*np.sum(WT*TAU**2*h*kv(1, k*TAU))


one = lambda n: 1 + 0*n
C0, C1, C2 = hc(one), hc(lambda n: 2 - 2*n), hc(lambda n: 4 - 12*n + 4*n*n)
D0, D1, D2 = hd(one), hd(lambda n: 3 - 2*n), hd(lambda n: 9 - 16*n + 4*n*n)


def pole(m, h, dock=False):
    """the zero of the denominator near z = -m^2, on the growing side, and the residue."""
    F = (lambda z: 1 + m*m*z*Phi(z, h)**2) if dock else lambda z: 1 + m*m*Phi(z, h)
    z = -m*m*(1 + 1e-3) - 0.001j*m*m
    for _ in range(60):
        e = 1e-6*abs(z)
        d = F(z)/((F(z + e) - F(z - e))/2/e)
        z -= d
        if abs(d) < 1e-13*abs(z):
            break
    e = 1e-5*abs(z)
    G = (F(z + e) - F(z - e))/2/e
    M = np.sqrt(-z)
    M = M if M.real > 0 else -M
    return M, Phi(z, h)/G if not dock else None


l = 0.07
M, Z = pole(4*l, C0)
row('massive-sum-continuum-limit', 'Im m_c at m = 4 and l = 0.07', '0.20592', abs(M.imag)/l)
M1_, _ = pole(4*l, C1)
row('growing-mode-kernel-profile', 'the pole with one more hop', '4.06751', M1_.real/l)
row('growing-mode-kernel-profile', 'its imaginary part', '0.00492', abs(M1_.imag)/l)
for m, pr in ((0.3, '1.13'), (0.1, '1.04'), (0.05, '1.01')):
    row('docks-sprinkling', 'Re Z of a carrier at m l = %g'%m, pr, pole(m, C0)[1].real)
for m, pr in ((0.1, '1.008'), (0.02, '1.0003')):
    row('growing-mode-kernel-profile', 'Re Z at m l = %g'%m, pr, pole(m, C1)[1].real)
for m, pr, pd in ((0.1, '0.633', '2.98'), (0.05, '0.618', '3.83'), (0.02, '0.613', '4.92')):
    x, y = pole(m, D1, True)[0], pole(m, D0, True)[0]
    q = pole(m, C1)[0]
    row('growing-mode-kernel-profile', "the dock's real shift at m l = %g"%m, pr, (x.real - m)/m**3)
    row('growing-mode-kernel-profile', 'with the first weight', pd, (y.real - m)/m**3)
row('growing-mode-kernel-profile', 'the rate of a carrier, over m^5 l^4', '0.1875',
    abs(pole(0.02, C1)[0].imag)/0.02**5, some=0.01)
row('growing-mode-kernel-profile', 'of a dock', '0.75', abs(pole(0.02, D1, True)[0].imag)/0.02**5, some=0.01)
row('docks-sprinkling', 'the rate of a dock, over m^3 l^2', '1.92', abs(pole(0.01, D0, True)[0].imag)/0.01**3,
    some=0.01)
row('massive-sum-continuum-limit', 'of a carrier', '0.6124', abs(pole(0.01, C0)[0].imag)/0.01**3, some=0.01)
# the continuum's density
rho = lambda s, h: -Phi(complex(-s, 1e-9), h).imag/pi


def edge(h, dock):
    """the least mass at which a zero leaves the cut: the density of the continuum vanishes there."""
    g = np.linspace(0.05, 200, 4000)
    r = [rho(s, h) for s in g]
    out = []
    for j in range(len(g) - 1):
        if r[j]*r[j + 1] < 0:
            s0 = brentq(lambda s: rho(s, h), g[j], g[j + 1])
            f = Phi(complex(-s0, 1e-9), h).real
            out += [sqrt(1/(s0*f*f))] if dock else [sqrt(-1/f)] if f < 0 else []
    return min(out)


row('growing-mode-kernel-profile', 'no growing mode for a carrier up to', '1.14', edge(C2, False))
row('growing-mode-kernel-profile', 'for a dock up to', '0.34', edge(D2, True))
row('discreteness-lorentz', 'for a dock up to', '0.34', edge(D2, True))
row('discreteness-lorentz', 'for a carrier up to', '1.14', edge(C2, False))


def ninety(h):
    g = np.linspace(1e-3, 60, 6000)
    r = np.array([rho(s, h) for s in g])
    a = np.concatenate([[0], np.cumsum((r[1:] + r[:-1])/2*np.diff(g))])
    return float(np.interp(0.9, abs(a[:np.argmax(abs(a))])/1.0, g[:np.argmax(abs(a))])), a[-1]


x, t = ninety(C0)
row('docks-sprinkling', 'ninety hundredths of the continuum of a carrier below (1/l^2)', '4.3', x)
x, t2 = ninety(D0)
row('docks-sprinkling', 'of a dock', '2.3', x)
# small exact sums
t = 0.1
p = [t + (1 - t)/36] + [(1 - t)/36]*35
row('even-light', 'bits that the link as it was shares with the link as it comes back', '0.14', log(36)/log(2)
    + sum(v*log(v) for v in p)/log(2))
A = {}
lab = list(itertools.product(range(3), repeat=2))
sym = lambda a, b: (a[0]*b[1] - a[1]*b[0])%3
for T in lab:
    s = [a for a in lab if T == (0, 0) or sym(a, T) == 1]
    for a in s:
        b = tuple((T[i] - a[i])%3 for i in (0, 1))
        A[a, b] = A.get((a, b), 0) + 1/9/len(s)
H = lambda q: -sum(v*log(v) for v in q)/log(2)
m = {}
for (a, b), v in A.items():
    m[a] = m.get(a, 0) + v
row('ring-where-records-lie', 'bits that the outcomes of two closing swaps share', '1.19',
    2*H(m.values()) - H(A.values()))
nz = [a for a in lab if a != (0, 0)]
pr = [(a, b) for a in nz for b in nz if a != b]
same('ring-where-records-lie', 'pairs that turn the color and are not alike; undone; not commuting',
     (56, 8, 48), (len(pr), sum((a[0] + b[0])%3 == 0 and (a[1] + b[1])%3 == 0 for a, b in pr),
                   sum(sym(a, b) != 0 for a, b in pr)))
for t, a, b in ((2, '0.25', '0.75'), (3, '0.333', '0.667'), (4, '0.375', '0.625'), (5, '0.4', '0.6')):
    row('walk-spins', 'the lower spin after %d ticks'%t, a, (t - 1)/2/t)
    row('walk-spins', 'the higher', b, (t + 1)/2/t)
y = np.array(P.at_Ma[3], float)
y2 = y.copy()
y2[6] = 0.002
a, b = [chain.run_sm(v, P.Ma/P.G, P.Mt/P.G)[6] for v in (y, y2)]


def links(N, seed):
    """links per element of a sprinkling of N places in a causal diamond of 3+1 dimensions."""
    r = np.random.default_rng(seed)
    p = np.empty((0, 4))
    while len(p) < N:
        q = np.column_stack([r.uniform(-1, 1, 20*N), r.uniform(-1, 1, (20*N, 3))])
        q = q[np.linalg.norm(q[:, 1:], axis=1) < 1 - abs(q[:, 0])]
        p = np.vstack([p, q])
    p = p[:N]
    p = p[np.argsort(p[:, 0])]
    d = p[None, :, 0] - p[:, None, 0]
    R2 = ((p[None, :, 1:] - p[:, None, 1:])**2).sum(axis=2)
    C = ((d > 0) & (d*d > R2)).astype(np.float32)
    return ((C > 0) & (C@C == 0)).sum()/N


for N, pr, k in ((1000, '17.2', 6), (2000, '26.8', 3)):
    row('number-volume', 'links per element at N = %d'%N, pr, np.mean([links(N, s) for s in range(k)]),
        some=0.056, note='by random draws; one draw scatters by 4%')
for l, nm, pr, x in (('results-map', 'para-positronium', '7989.62', O['pPs']),
                     ('results-map', 'm_p/m_e', '1836.15267344', PROTON),
                     ('results-map', 'm_mu/m_e', '206.7682849', MU_E),
                     ('results-map', '|V_us|', '0.2243', O['Vus']), ('results-map', 'phi_3', '63.9', O['phi3']),
                     ('results-map', 'delta', '264', O['delta']),
                     ('results-map', '1/alpha(0)', '137.035999190', AINV),
                     ('results-map', 'sin^2 theta_W(M_Z)', '0.23127', float(P.s2)),
                     ('one-orientation', 'sin 2 phi_1', '0.726', O['phi1']),
                     ('whole-numbers', 'Table: 1/alpha(0)', '137.0360', AINV)):
    row(l, nm, pr, x)
base = float(P.s2)
old = chain.DRESS
chain.DRESS = 0.208
row('thirty', 'sin^2 theta_W(M_Z) if a closed qubit responded as in a bath, 0.208', '0.237',
    float(chain.Point(near=P).s2))
row('closure-dressing', 'the same', '0.237', float(chain.Point(near=P).s2))
chain.DRESS = old
tk = chain.tick_angle
chain.tick_angle = lambda ia, g, *cloud: 0.5 - 1.2*(0.5 - tk(ia, g))
row('one-rule-principles', 'sin^2 theta_W(M_Z) with three to two', '0.226', float(chain.Point(near=P).s2))
chain.tick_angle = tk
J = 8*log(2)/3
Z = 1 + 3*exp(-J)
row('closure-dressing', 'the singlet weight in a bath', '0.68', 1/Z)
row('closure-dressing', 'the response there', '0.208', (1 - exp(-J))/(2*J*Z) + exp(-J)/(2*Z))
row('closure-dressing', 'the response of the closed one', '0.271', old)
close()
