"""Secs. S10 (Symmetries), S11 (Particles), S12 (Statistics), S13 (Generations), and S14 (Interactions)."""
import itertools
import math
from fractions import Fraction as Fr
from math import exp, log, pi, sqrt

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq
from scipy.special import i0e, i1e, zeta

from ledger import bound, close, row, same
from ours import AINV, ALPHA, chain, MA, our, PROTON
from rules import alpha_inv, ME, MU_E, O, P


MEV = ME*1e3
M1 = lambda s: (s/67)**2*MEV
hb = 6.582119569e-25
HBC = 1.973269804e-16
GN = 6.70883e-39
V = 246.22
g2 = chain.STEP_WEIGHT**2
# Sec. S10 (Symmetries)
Mu, Md = [np.array(m) for m in chain._texture(0.0)]
du, dd = np.linalg.det(Mu).real, np.linalg.det(Md).real
Pu, Pd = [np.array(m) for m in chain.texture(0.0)]
nu = np.linalg.det(Pu).real/np.prod(np.diag(Pu)).real
row('proof-strongcp', 'det M_u over its diagonal', '-0.2619', nu)
row('proof-strongcp', 'the same by the formula', '-0.2619', 1 - g2*(9/8 + 32/243))
row('proof-strongcp', 'each step once', '0.579', 1 - g2*(3/8 + 32/729))
s = np.array([85/1125, 1, 4455/1125])
row('proof-count', 'the determinant of the down members', '-1.82', np.linalg.det(Pd).real)
row('proof-count', 'of the up members', '-581', np.linalg.det(Pu).real)
Ms = np.triu(Pu) + np.triu(Pu, 1).T
row('proof-strongcp', 'the up quark heavier if the phase went by the dock', '7.3',
    np.linalg.svd(Ms, compute_uv=False)[-1]/min(abs(np.linalg.eigvalsh(Pu))))
mx = float(chain.END['mX'])*MA
row('conservation-per-act', 'M_a^4/m^5 for a relic (s)', '2e-14', MA**4/mx**5*hb)
row('conservation-per-act', 'lg for a proton (years)', '44', log(MA**4/0.93827**5*hb/3.15576e7)/log(10))
Rr, Th, T0 = 14.2e3*3.0856776e22, float(chain.END['T'])*MA, 2.7255*8.617333e-14
row('magnetic-charge', 'lg of what is left of a thing in every cell after 160 e-folds', '-110',
    (log(4*pi/3*Rr**3*(MA/HBC)**3) + 3*log(T0/Th) + log(3.93/105) - 480)/log(10), some=0.015)
row('conservation-per-act', '|p| at 13.6 TeV', '1.85e-15', 13.6e3/MA)
row('conservation-per-act', 'its square', '3e-30', (13.6e3/MA)**2)
row('conservation-per-act', "lg of today's H in eV", '-33', log(2.1332e-35*our('H_0'))/log(10), some=0.01)
bound('conservation-per-act', 'the least N_eff of a massless carrier (at least 0.05), its inverse', '20',
      1/(4/7*2*(43/4/106.75)**(4/3)))
row('strong-phase', 'theta by d_n = -0.00152 theta', '1.2e-10', 1.8e-26/0.00152e-13)
row('strong-phase', 'theta by -0.0050', '3.6e-11', 1.8e-26/0.0050e-13)
row('magnetic-charge', 'relics through a square centimeter, in 10^-8', '7',
    0.3/(float(chain.END['mX'])*MA)*2.8e7/4/pi*1e8, some=0.1, note='0.3 GeV/cm^3 at 280 km/s')
# Sec. S11 (Particles)
row('labels-read-docks', 'sixteen bare units (keV)', '1.8', 16/67**2*ME*1e6)
row('proof-lemma-lem-core', 'a lepton of 40 ways (MeV)', '0.18', M1(40))
row('proof-lemma-lem-core', 'm_mu/m_e with 62 ways', '241', (963/62)**2)
row('one-core', 'measured from one corner (MeV)', '4.9', M1(207))
row('bodies-full-valence', '47 ways (MeV)', '0.2515', M1(47))
row('light-webs-anomaly', '47 ways (MeV)', '0.25', M1(47))
row('qudits-dimension-five-or', 'a sixth and a fifth dimension: 132 ways (MeV)', '1.98', M1(132))
row('qudits-dimension-five-or', '113 ways (MeV)', '1.45', M1(113))
row('one-core', '92 and 97 ways, near 1 MeV', '1', (M1(92) + M1(97))/2, some=0.05)
row('contact-census', '97 ways (MeV)', '1.07', M1(97))
row('contact-census', '69 ways over m_e', '1.06', (69/67)**2)


def loops(k, n):
    """rings of n sites with k kinds, up to rotation and reflection (Burnside)."""
    r = sum(k**math.gcd(i, n) for i in range(n))
    f = n*k**((n + 1)//2) if n%2 else n//2*(k**(n//2) + k**(n//2 + 1))
    return (r + f)//(2*n)


same('proof-lemma-lem-core', 'simple cycles of three to six sites', 162, sum(loops(3, n) for n in (3, 4, 5, 6)))


def vac(M, m):
    """(g-2)/2 of a lepton of mass m from a loop of one of mass M, over (alpha/pi)^2."""
    K = lambda s: quad(lambda x: x*x*(1 - x)/(x*x + (1 - x)*s/m**2), 0, 1, epsabs=1e-13)[0]
    # s = 4 M^2/t
    f = lambda t: K(4*M*M/t)*sqrt(1 - t)*(1 + t/2)/t
    a = quad(lambda y: f(exp(-y))*exp(-y), 0, 60, epsabs=1e-13, epsrel=1e-10, limit=400)[0]
    return a/3


E = (ALPHA/pi)**2
row('qudits-dimension-five-or', 'the loop of the electron in the muon', '1.0942583', vac(1, 206.7682827),
    some=3e-6)
row('bodies-full-valence', "the electron's moment moved by the lepton of 47 ways", '2.45e-7',
    E*vac((47/67)**2, 1))
row('dark-doublet', 'by one of 63 ways', '1.0e-7', E*vac((63/67)**2, 1))
row('dark-doublet', 'its mass (MeV)', '0.45', M1(63))
row('qudits-dimension-five-or', 'at dimension five', '7.5e-9', E*vac((132/67)**2, 1))
row('qudits-dimension-five-or', 'at six', '1.3e-8', E*vac((113/67)**2, 1))
row('qudits-dimension-five-or', "the muon's, at five", '3.6e-6', E*vac((132/67)**2, MU_E))
row('qudits-dimension-five-or', 'at six', '4.1e-6', E*vac((113/67)**2, MU_E))
Sd = lambda d: 27 + 3*d + 2*d*(d - 1) + 4*(d - 2)//2
same('qudits-dimension-five-or', 'the lightest at dimension six (and the electron at four)', (113, 67),
     (Sd(6), Sd(4)))
same('qudits-dimension-five-or', 'the first even dimension past 102.6 GeV', 122,
     next(d for d in range(4, 400, 2) if M1(Sd(d)) > 102.6e3))
same('contact-census', 'the quarks', (1125, 4455), ((107 + 18)*9, (147 + 18)*27))
same('contact-census', 'with a second loop of rank three', (127, 1503, 5589),
     (67 + 60, (107 + 60)*9, (147 + 60)*27))
same('contact-census', 'open labels', (1152, 5103), (128*9, 189*27))
same('contact-census', 'the least first powers', (67, 963, 3969, 85, 1125, 4455),
     (27 + 40, 9*(27 + 80), 27*(27 + 120), 45 + 40, 9*(45 + 80), 27*(45 + 120)))
same('one-unit-color-gauss', 'the fourth generation', 15228, (198 - 10)*3**4)
same('one-unit-color-gauss', 'two strings', (103, 1287, 4941), (85 + 18, 9*(107 + 36), 27*(147 + 36)))
same('bodies-full-valence', 'by their ququarts', (47, 603, 2349), (27 + 20, 9*(27 + 40), 27*(27 + 60)))
same('under-acts', 'the states of the orbits', (1620, 3840, 2160), (1674 - 54, 3968 - 128, 2232 - 72))
n = sum((a[0] + b[0] + d[0])%3 != 0 for a in itertools.product(range(3), repeat=2)
        for b in itertools.product(range(3), repeat=2) for d in itertools.product(range(3), repeat=2))
same('ring-from-charge', "triples with the square's class not trivial", 486, n)
# Sec. S12 (Statistics)
row('statistics-numbers', 'stability holds by a factor', '1.458', AINV/94)
row('statistics-numbers', 'Z at most', '87.2', 2/pi*AINV)
row('statistics-numbers', 'atoms in a thermal cube', '2.61', zeta(1.5))
r = solve_ivp(lambda x, y: [y[1], -y[0]**3 - 2*y[1]/x] if y[0] > 0 else [y[1], 0], (1e-6, 8), [1, -1e-6/3],
              rtol=1e-11, atol=1e-13, events=[lambda x, y: y[0]])
x, th = r.t_events[0][0], r.y_events[0][0][1]
w3 = -x*x*th
row('statistics-numbers', 'omega_3', '2.01824', w3)
row('statistics-numbers', 'the constant', '3.098', sqrt(3*pi)/2*w3)
kg = 1.602176634e-10/8.9875517873681764e16
Mpl = sqrt(1/(GN*O['G']))*kg
mu_ = 1.66053907e-27
Mch = sqrt(3*pi)/2*w3*Mpl**3/(2*mu_)**2
SUN = 1.98841e30
row('statistics-numbers', 'the limit, in suns', '1.456', Mch/SUN)
row('statistics-numbers', 'nucleons in it', '1.7e57', Mch/mu_)
row('statistics-numbers', 'G^(-3/2) m_n^-2, in suns', '1.85', Mpl**3/1.67492750e-27**2/SUN)
row('superconductors', 'vortices in the Crab pulsar', '9e17',
    2*pi*1.2e4**2*2*pi*29.6/(6.62607015e-34/2/1.6749275e-27), some=0.1, note='at a radius of 12 km')
row('superconductors', 'sqrt(m_e/m_p) Rydberg (K)', '3.7e3', 157887.5/sqrt(PROTON))
row('superconductors', 'm_H/m_Z', '1.37', O['MH']/O['MZ'])
y = np.array(P.at_Ma[3], float)
sol = chain.run_sm(y, P.Ma/P.G, P.Mt/P.G, dense=True)
eq = brentq(lambda l: (lambda z: 8*z[6] - z[1] - 0.6*z[0])(sol.sol(2*l)), log(P.Mt/P.G), log(1e8))
row('superconductors', 'the two masses are equal at (GeV)', '2e4', exp(eq))
# Sec. S13 (Generations)
R = lambda m, e: (m/e)**2
row('what-is-read', 'the bit counted beside the links', '1592', R(891*3, 67))
row('what-is-read', 'ticks alone recorded', '166', R(1017, 79))
row('what-is-read', 'm_mu/m_e', '184', R(909, 67))
row('what-is-read', 'or', '191', R(927, 67))
row('what-is-read', 'with the core divided too', '243', R(873, 56))
same('what-is-read', 'the measured leg recorded', (891, 3537, 20), (99*9, 131*27, 36 - 16))
row('what-is-read', 'm_mu/m_e', '177', R(891, 67))
row('what-is-read', 'both docks so', '193', R(819, 59))
same('what-is-read', 'ways then', (59, 819, 3321), (67 - 8, 9*(107 - 16), 27*(147 - 24)))
# a hub with a (3,4) link of rank three on 1, 2, 3 and (2,4) links on (1, 2), (4, x), and (4, y): Lemma s-found-site(v)
eps4 = np.zeros((4,)*4)
for p in itertools.permutations(range(4)):
    eps4[p] = round(np.linalg.det(np.eye(4)[list(p)]))
for c2 in (0.2, 0.5, 0.8):
    c, k, e4 = sqrt(c2), sqrt(1 - c2), np.eye(4)
    legs = [e4[:2], [e4[3], [k, 0, c, 0]], [e4[3], [0, k, c, 0]], e4[:3]]
    psi = np.einsum('ijkl,ai,bj,ck,tl->abct', eps4, *map(np.array, legs))
    psi /= np.linalg.norm(psi)
    ends = [np.tensordot(psi, psi, ([j for j in range(4) if j != i],)*2) for i in range(4)]
    pair = np.tensordot(psi, psi, ((0, 3), (0, 3))).reshape(4, 4)
    other = np.tensordot(psi, psi, ((2, 3), (2, 3))).reshape(4, 4)
    same('found-pair', 'a hub of rank three: three uniform ends, rank three, the two chances, c^2 = %s' % c2, True, bool(
        all(np.allclose(x, np.eye(2)/2) for x in ends[:3]) and np.linalg.eigvalsh(ends[3])[0] > 1e-3
        and np.isclose(np.linalg.eigvalsh(pair)[-1], (1 + 3*c2)/2/(1 + c2))
        and np.allclose(other, np.diag(np.diag(other))) and np.isclose(np.diag(other).max(), 1/2/(1 + c2))))
w20 = {1: 6 + 24 + 3, 3: 10 + 6, 2: 24, 6: 3}
row('what-is-read', 'the measurements through the qubits, 1/alpha(0)', '94', alpha_inv(w20, 20*20*24))
same('dark-doublet', 'the twelve others', (63, 927, 891, 3861, 3753, 3645),
     (67 - 4, 9*103, 9*99, 27*143, 27*139, 27*135))


def anomalies(q=Fr(0), e=Fr(0)):
    YQ, Yu, Yd = Fr(1, 6) + q, Fr(2, 3) + q, Fr(-1, 3) + q
    YL, Ye = Fr(-1, 2) + e/2, Fr(-1) + e
    return (3*YQ + YL)/2, 6*YQ**3 - 3*Yu**3 - 3*Yd**3 + 2*YL**3 - Ye**3


same('anomalies', 'the quarks shifted by 1/9', ('1/6', '-1/2'), tuple(map(str, anomalies(q=Fr(1, 9)))))
same('anomalies', 'the electron by -1/2', ('-1/8', '57/32'), tuple(map(str, anomalies(e=Fr(-1, 2)))))
same('anomalies', 'the content as it is', ('0', '0'), tuple(map(str, anomalies())))
same('one-dark-doublet', '2^n - 2', (6, 30, 126), tuple(2**k - 2 for k in (3, 5, 7)))
same('one-dark-doublet', 'n 2^(n-1)', (12, 80, 448), tuple(k*2**(k - 1) for k in (3, 5, 7)))
# Sec. S14 (Interactions)
row('unitarity-fixes', '|delta| allowed up to M_a, lg', '-32', log(4*pi*V**2/MA**2)/log(10), some=0.01)
m3 = float(P.nu['m'][2])*ME
b = 4*pi*V**2/sqrt(3)/m3
row('unitarity-fixes', 'the bound (GeV)', '9e15', b)
row('unitarity-fixes', 'below M_a by', '800', MA/b, some=0.06)
row('unitarity-fixes', '|delta| up to there, lg', '-26', log(4*pi*V**2/b**2)/log(10), some=0.01)
row('reading-lagrangian', 'v below that of G_F (errors)', '-33', (O['v'] - 246.21965)/6e-5)
row('reading-lagrangian', 'the same (%)', '-0.0008', 100*(O['v']/246.21965 - 1))
row('reading-lagrangian', 'E/M_a at colliders', '2e-15', 13.6e3/MA)
row('reading-lagrangian', 'the top short of c', '3e-34', (172.36/MA)**2/2)
row('reading-lagrangian', 'the electron', '2e-45', (ME/MA)**2/2)
row('reading-lagrangian', '(E/M_a)^2 at the LHC', '3e-30', (13.6e3/MA)**2)
k = 1/16/pi**2


def loop1(t, z):
    g1, g2_, g3, yt, yb, ya, l = z
    T = 3*yt + 3*yb + ya
    return [8.2*k*g1*g1, -19/3*k*g2_**2, -14*k*g3*g3, 2*k*yt*(1.5*(yt - yb) + T - 17/20*g1 - 9/4*g2_ - 8*g3),
            2*k*yb*(1.5*(yb - yt) + T - g1/4 - 9/4*g2_ - 8*g3), 2*k*ya*(1.5*ya + T - 9/4*(g1 + g2_)),
            k*(24*l*l + 4*l*T - l*(9*g2_ + 1.8*g1) + 3/8*(2*g2_**2 + (g2_ + 0.6*g1)**2) - 2*(3*yt*yt + 3*yb*yb
            + ya*ya))]


t0 = log(P.Mt/P.G)
up, dn = [solve_ivp(loop1, (t0, log(e/P.G)), sol.sol(2*t0), rtol=1e-9, dense_output=True) for e in (P.Ma, P.MZ)]
gm = lambda l: (lambda z: (12*z[6] + 6*z[3] + 6*z[4] + 2*z[5] - 4.5*z[1] - 0.9*z[0])*k)((up if l > t0
        else dn).sol(l))
for nm, m, pr in (('m_H', P.Mh, '-0.020'), ('M_Z', P.MZ, '-0.021')):
    row('reading-lagrangian', 'xi_H at ' + nm, pr, (exp(-quad(gm, log(m/P.G), t0)[0] - quad(gm, t0,
            log(P.Ma/P.G), limit=200)[0]) - 1)/6)
RS = 2953.25
lp = HBC*sqrt(GN)
row('reading-lagrangian', "the photon's term for a solar mass", '-25', -13/45*log(RS/lp))
row('reading-lagrangian', 'over A/4G', '2e-76', 13/45*log(RS/lp)/(pi*RS**2/lp**2))
row('reading-lagrangian', 'where it begins (mm)', '0.39', HBC/(float(P.nu['m'][0])*ME)*1e3)
row('reading-lagrangian', "the photon's part of Newton's potential at a meter", '2e-71', 4/15/pi*lp**2)
I = lambda b: i1e(b)/i0e(b)
a0 = float(P.at_Ma[0])
b = 8.3
row('acts-gauge-weights', '1/e^2', '8.3', a0/4/pi)
row('acts-gauge-weights', "Wilson's coupling that has Villain's first character", '8.83',
    brentq(lambda x: I(x) - exp(-1/2/b), 2, 50))
row('acts-gauge-weights', "Villain's that has Wilson's", '7.77', -1/2/log(I(b)), some=0.002)
row('acts-gauge-weights', "Wilson's", '8.8', brentq(lambda x: I(x) - exp(-1/2/b), 2, 50))
row('acts-gauge-weights', 'beta at alpha = 1', '0.08', 1/4/pi)
z = P.at_Ma[3]
row('acts-gauge-weights', 'the mean weight of a link, a unit of charge', '0.94', exp(-1/2/b))
row('acts-gauge-weights', 'a weak doublet', '0.91', exp(-z[1]*3/8))
row('acts-gauge-weights', 'a color triplet', '0.85', exp(-z[2]*2/3))
row('sec:s-weak', "the cloud's part of the weak angle", '-0.000211',
    -4*pi/a0*chain.DRESS*chain.DRESS_CLOUD*z[1]*-1*-1)
row('sec:s-weak', 's_l^2 less s^2', '0.00032', O['se_h'] - float(P.s2))
row('sec:s-weak', 'alpha_s(M_Z)', '0.1191', O['als'])
close()
