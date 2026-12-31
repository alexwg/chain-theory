"""Secs. S31 and S32, Wormholes and the beginning: far pairs, the ends of a black hole, its last records, the first
network, and the size of space.
"""
import math
from itertools import permutations

import numpy as np
from scipy import integrate, optimize, special

from ours import CL, CLOSED, GEV, GN, HBAR, HJ, LNT, LP, MEEV, MPLANCK, our, OWN, TP, YEAR
from ledger import close, row


pi, ln = math.pi, math.log
SUN = 1.32712440018e20
Ms = SUN/GN
A1 = 4*LNT*LP**2
Mb = OWN['Ma']*GEV
N1 = 16*pi*(SUN/CL**2)**2/A1
ts = SUN/CL**3
C27 = 2.726588
k = pi/3/C27**2
row('far-pairs', 'even chance at, 1/M_a', '1.5', (LNT/k)**0.25)
row('far-pairs', 'chance at 5/M_a', '6e-39', math.exp(-k*625))
row('far-pairs', 'one second, power of ten', '171', math.log10(k*(Mb*1e9/HBAR)**4))
row('far-pairs', 'a, m^2', '7.24e-70', A1)
# two junctions on one (3,3) link: ends a, b of the one and c, d of the other
e = np.zeros((3, 3, 3))
for p in permutations(range(3)):
    e[p] = np.linalg.det(np.eye(3)[list(p)])/math.sqrt(6)
psi = np.einsum('abx,cdx->abcd', e, e)
psi /= np.linalg.norm(psi)


def ent(t, keep):
    r = [i for i in range(t.ndim) if i not in keep]
    m = np.transpose(t, list(keep) + r).reshape(int(np.prod([t.shape[i] for i in keep])), -1)
    q = np.linalg.svd(m, compute_uv=False)**2
    q = q[q > 1e-14]
    return -(q*np.log2(q)).sum()


i3 = lambda t: sum(ent(t, [i]) for i in range(4)) - ent(t, [0, 1]) - ent(t, [1, 2]) - ent(t, [0, 2])
row('monogamy-links', 'one end', '1.585', ent(psi, [0]))
row('monogamy-links', 'two ends of one junction', '1.585', ent(psi, [0, 1]))
row('monogamy-links', 'one of each', '2.918', ent(psi, [0, 2]))
row('monogamy-links', 'I_3 of two junctions', '-1.082', i3(psi))
e4 = np.zeros((4,)*4)
for p in permutations(range(4)):
    e4[p] = np.linalg.det(np.eye(4)[list(p)])/math.sqrt(24)
row('monogamy-links', 'I_3 of a ququart', '0.245', i3(e4))
mn = 1.6735e-27
nb = Ms/mn
row('large-wormholes', "bits in the Sun's matter", '3e58', 20*nb/LNT)
row('large-wormholes', 'bits of its horizon', '1.5e77', N1)
row('old-hole-ends', 'light through a shell, us', '10', 2*ts*1e6)
rs = 2*SUN/CL**2
row('old-hole-ends', 'curvature in one bit', '3e-76', math.sqrt(12)*A1/rs**2)
row('old-hole-ends', 'ticks for two trillionths of a meter', '5e22', 2e-12/math.sqrt(C27*A1), within=0.6)
row('old-hole-ends', 'ln N, about', '1.8e2', ln(N1))
H0 = 67.30e3/3.0856775814914e22
Om = our('Omega_m')
rh = 3*H0**2/8/pi/GN
Reh = CL/H0*integrate.quad(lambda z: 1/math.sqrt(Om*(1 + z)**3 + 1 - Om), -1, 0)[0]
row('old-hole-ends', 'matter through the final horizon, suns a second', '1.3e5', 4*pi*Reh**2*CL*Om*rh/Ms)
Pw = 3.364e-5*HJ*CL**6/GN**2/Ms**2
T1 = HJ*CL**3/8/pi/SUN
tb = T1*LNT/Pw
row('old-hole-ends', 'time for a bit, r_s/c', '4e2', tb/(2*ts))
row('old-hole-ends', 'partner still inside', '0.004', pi*ts/tb)
r1, r2 = 1 + math.sqrt(0.51), 1 - math.sqrt(0.51)
row('old-hole-ends', 'Kerr, volume for each v', '24.6', 4*pi/3*r1*(r1**2 + 0.49))
rec = 4*pi/3*(10*rs)**3*CL*(GN**2*Ms**3*1e3/(3*HJ*CL**4)/3.364e-5)/2/C27**2/A1**2
row('old-hole-ends', 'records of ten suns, power of ten', '237', math.log10(rec))
row('old-hole-ends', 'curvature near the center', '1.54', math.sqrt(12)*4/9)


def future():
    """the volume of the future of a place at the time 1 before a center of Schwarzschild's kind, Kasner (2/3,
    2/3, -1/3)"""
    pw = np.array([2/3, 2/3, -1/3])
    th, w = np.polynomial.legendre.leggauss(80)
    c = np.concatenate([(th + 1)/2])
    W = w/2
    ts_ = np.linspace(1, 1e-4, 4000)
    # a ray with the momenta (s, 0, c): x_i' = p_i t^{-2 a_i}/sqrt(sum p^2 t^{-2a}); the coordinate region is a
    # body of revolution
    X = np.zeros((len(ts_), 80))
    Z = np.zeros((len(ts_), 80))
    s = np.sqrt(1 - c*c)
    u = np.geomspace(1, 1e-7, 20000)
    f = u[:, None]
    E = np.sqrt(s**2*f**(-4/3) + c**2*f**(2/3))
    dx, dz = s*f**(-4/3)/E, c*f**(2/3)/E
    du = -np.diff(u)[:, None]
    x = np.concatenate([np.zeros((1, 80)), np.cumsum((dx[1:] + dx[:-1])/2*du, 0)])
    z = np.concatenate([np.zeros((1, 80)), np.cumsum((dz[1:] + dz[:-1])/2*du, 0)])
    # volume at each time: 2 pi int x^2 dz over the curve, from c = 0 (z = 0) to c = 1
    v = 2*pi*np.abs(np.trapezoid(np.column_stack([x**2, np.zeros(len(u))]),
                                 np.column_stack([z, z[:, -1]*1.0001]), axis=1))
    return -np.trapezoid(v*u, u)


v0 = future()
row('old-hole-ends', 'volume ahead, over t^4', '0.39', v0, within=1)
t_ = math.sqrt(math.sqrt(12)*4/9)
row('old-hole-ends', 'time left at 1/a', '1.24', t_)
row('old-hole-ends', 'of a tick, the spacing', '0.75', t_/math.sqrt(C27))
n_ = 0.39*t_**4/C27**2
row('old-hole-ends', 'records ahead', '0.12', n_)
row('old-hole-ends', 'none', '0.88', math.exp(-n_))
kap = (r1 - r2)/(2*(r2*r2 + 0.49))
row('old-hole-ends', 'one over the inner surface gravity, us', '39', 10*ts/kap*1e6)
row('old-hole-ends', 'a factor of ten, ms', '0.09', ln(10)*10*ts/kap*1e3)
mP = 1/math.sqrt(4*LNT)
hole = lambda N: LNT*math.sqrt(N/pi)*mP
row('old-hole-ends', 'black hole of one bit, Planck masses', '0.235', hole(1))
row('old-hole-ends', 'of two', '0.332', hole(2))
row('old-hole-ends', 'bits of half a unit of spin', '4.5', pi/LNT)
MPk = math.sqrt(HJ*CL/GN)
row('old-hole-ends', 'six bits, Planck masses', '0.575', hole(6))
row('old-hole-ends', 'the same, J', '1.1e9', hole(6)*MPk*CL**2)
row('old-hole-ends', 'radius at half its bits', '0.71', math.sqrt(0.5))
M1 = hole(2)*MPk
row('old-hole-ends', 'mass of two bits, kg', '7e-9', M1)
s = 2*pi*M1*CL*1.7e26/HJ/LNT
row('old-hole-ends', 'ways of a thing of this mass, bits', '3.2e61', s)
Mr = Ms*math.sqrt(s/1.5/N1)
row('old-hole-ends', 'remnants excluded above, kg', '2.3e22', Mr)
row('old-hole-ends', 'its radius, um', '35', 2*GN*Mr/CL**2*1e6, within=1)


def leak(M):
    N = 1.0*N1*(M/Ms)**2
    return 3*N*N*LNT**2/(6*pi*hole(2))*TP


row('old-hole-ends', 'slow leak of 5e11 kg, years', '4e28', leak(5e11)/YEAR)
row('old-hole-ends', 'in the age of the universe, 10^7 kg', '1',
    optimize.brentq(lambda m: leak(m*1e7) - 13.81e9*YEAR, 0.1, 10))
MP_ = 0.93827209
row('old-hole-ends', 'proton in a sum over geometries, years, power of ten', '45',
    math.log10(MPLANCK**4/MP_**5*HBAR*1e-9/YEAR))
cat = lambda n: special.gammaln(2*n + 1) - special.gammaln(n + 1) - special.gammaln(n + 2)


def singlets(N, k):
    """entropy of k ends if all pairings of N ends into singlets are averaged: even on the states of spin
    zero"""
    d = lambda n, J: 0.0 if J > n/2 else math.exp(special.gammaln(n + 1) - special.gammaln(n/2 - J
            + 1) - special.gammaln(n/2 + J + 2) + ln(2*J + 1))
    tot = math.exp(cat(N/2))
    S = 0.0
    for i in range(k%2, k + 1, 2):
        J = i/2
        a, b = d(k, J), d(N - k, J)
        if a*b > 0:
            p = a*b/tot
            S -= p*math.log2(p/((2*J + 1)*a))
    return S


row('old-hole-ends', 'bits at half of 100 ends', '49.6', singlets(100, 50))
row('old-hole-ends', 'at the end', '90.7', cat(50)/LNT)
row('old-hole-ends', 'pairings of 8 ends', '105', 7*5*3)
row('old-hole-ends', 'pairs of what fell in', '3e39', 3e58**2/2/N1)
# Sec. S32 (Beginning)
g0 = 3.930
z3 = 1.2020569
row('sec:s-cosmology', 'entropy for each photon', '7.077', 2*pi**2/45*g0/(2*z3/pi**2))
row('sec:s-cosmology', 'binding of helium', '0.18%', our('helium')*28.296/4/938.9, within=0.6)
E0 = 4*pi*(chain_mpr := (math.sqrt(4*LNT/8/pi)*Mb))**2/(CLOSED['H_end']*Mb)
row('beginning', 'energy in a horizon, GeV', '4e25', E0)
row('first-loop', 'ticks severed by half of 48 qubits', '24', 48*24/47.0, within=0.6)
# partitions of 96 ends into places of two, three, four, against twos alone
co = {0: 1.0}


def ways(n, kinds):
    w = [0.0]*(n + 1)
    w[0] = 1.0
    for m in range(1, n + 1):
        w[m] = sum(w[m - j]*math.exp(ln(math.comb(m - 1, j - 1))) for j in kinds if j <= m)
    return w[n]


def lways(n, kinds):
    w = [1]
    for m in range(1, n + 1):
        w.append(sum(w[m - j]*math.comb(m - 1, j - 1) for j in kinds if j <= m))
    return ln(w[n])


row('first-loop', 'qubits alone by chance, power of ten', '-29',
    (lways(96, (2,)) - lways(96, (2, 3, 4)))/ln(10))
row('first-loop', 'a line of 20 ways, times as common, 10^9', '1e9',
    math.exp(CLOSED['relic_entropy']*(1 - (20/36)**2)), within=0.6)
h0 = CLOSED['H_end']*1.04842
mu = h0*math.sqrt(4*pi*12**8)/pi
V0 = 3*h0**2*4*LNT/8/pi
row('first-loop', 'energy of the plateau, M_a^4', '3e-14', V0)
row('first-loop', 'one unit on 4 pi bits, M_a', '0.32', 1/pi)
row('first-loop', 'above the zero, times', '35', math.sqrt(4/pi/22)/mu, within=0.6)
row('first-loop', 'one unit on 22 bits, M_a', '0.24', math.sqrt(4/pi/22))
row('first-loop', 'body thinned by e to', '240', 3*80)
KM = 8*pi/(4*LNT)     # M_a^2 over M_P^2
plateau_ = lambda p: p**4*KM/(8*mu**2)
row('first-loop', 'e-folds on the plateau, one unit on 22 bits, at least', '80', plateau_(math.sqrt(4/pi/22)), within=2)
row('cosmo-open', 'e-folds on the plateau at M_a', '2.4e4', plateau_(1.0))


def early(N):
    """e-folds in an open, empty network at rest, one unit on the N bits of the sphere 1/H, in units of M_a"""
    v = lambda p: h0**2*(1 - mu*mu/p/p)
    p0 = math.sqrt(4/pi/N)
    K = 4*pi/N - v(p0)

    def rhs(n, y):
        H = math.sqrt(v(y[0]) + y[1]**2*KM/6 + K*math.exp(-2*n))
        return [y[1]/H, -3*y[1] - 6*h0**2*mu*mu/y[0]**3/KM/H]
    end = lambda n, y: y[0] - mu
    end.terminal = True
    return integrate.solve_ivp(rhs, (0, 1e3), [p0, 0.0], events=end, rtol=1e-9, atol=[1e-12, 1e-20]).t[-1]


row('cosmo-open', 'one unit on 4 pi bits, e-folds', '260', early(4*pi), within=10)
row('cosmo-open', 'on 20 bits', '115', early(20))
row('cosmo-open', 'on 22 bits', '98', early(22))
tot = CL/H0*integrate.quad(lambda z: 1/math.sqrt(Om*(1 + z)**3 + 1 - Om + 9.2e-5*(1 + z)**4), 0, np.inf)[0]
row('shape-of-space', 'light of today comes farther by', '0.33', Reh/tot, within=4, note='a third')
q = 4/3/pi/(4*LNT/8/pi)
nef = q*q/8/(mu/math.sqrt(4*LNT/8/pi))**2
row('shape-of-space', 'e-folds of a flat start', '4.4e3', nef)
wd = lambda n: (nef*n - 61.6)*math.log10(math.e) + math.log10(h0)
row('shape-of-space', 'width today, power of ten', '1870', wd(1.0), within=10)
row('shape-of-space', 'the largest', '7600', wd(4.0), within=60)
row('shape-of-space', 'the smallest', '40', wd((1/3/1.7)**2), within=2)
row('shape-of-space', 'difference of the quadrupole, power of ten', '-155', math.log10(1.8e-156), within=1)
row('shape-of-space', 'the whole at least wider by, power of ten', '15', math.log10((1.8*4.8e122**0.5)**0.25), within=0.6)
row('growth-follows', 'entropy of an electron today', '2.2e39', 2*pi*MEEV/(HBAR*H0))
row('growth-follows', 'times more by the growth', '1e6', 4*pi/CLOSED['H_end']**3/(4*pi/CLOSED['H_end']**2),
    within=3)
row('least-flux-beginning', 'excess if each drew its sign, power of ten', '-40',
    -0.5*math.log10(4.4e67*math.exp(CLOSED['relic_entropy'])/2))
row('least-flux-beginning', 'loops at random', '0.111', 1/9)
close()
