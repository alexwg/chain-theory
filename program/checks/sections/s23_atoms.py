"""Sec. S23, Atoms: levels, exchange, the atom as a pair, the numbers for atoms, and the rings of bonds."""
import math

import mpmath as mp_
import numpy as np
from scipy import integrate, optimize

from ours import AINV, AL, CL, HBAR, HBARC, KB, LNT, LP, MEEV, MP
from ledger import bound, close, row


ln2 = LNT
pi = math.pi
L = 'atoms-levels'
row(L, 'loss of the magnet, ppm', '17.75', AL**2/3*1e6)


# p:atoms-levels, a ball of charge, radius 0.05/m, Z alpha = 0.9, Dirac ground state
def ball(Za=0.9, R=0.05):
    V = lambda r: -Za/r if r > R else -Za*(3 - (r/R)**2)/(2*R)
    def shoot(E, full=False):
        # G' = G/r + (E+1-V)F ; F' = -F/r - (E-1-V)G   (kappa=-1)
        f = lambda r, y: [y[0]/r + (E + 1 - V(r))*y[1], -y[1]/r - (E - 1 - V(r))*y[0]]
        r0 = 1e-6
        a = integrate.solve_ivp(f, [r0, 1.0], [r0, -(E - 1 - V(0))*r0**2/3], rtol=1e-10, atol=1e-16,
                                dense_output=full, max_step=0.01)
        k = math.sqrt(1 - E*E)
        s = E*Za/k
        rm = 25.0
        b = integrate.solve_ivp(f, [rm, 1.0], [1e-8, -1e-8*math.sqrt((1 - E)/(1 + E))], rtol=1e-10, atol=1e-18,
                                dense_output=full)
        return a, b
    g = lambda E: (lambda a, b: a.y[0, -1]*b.y[1, -1] - a.y[1, -1]*b.y[0, -1])(*shoot(E))
    E = optimize.brentq(g, 0.44, 0.49, xtol=1e-9)
    a, b = shoot(E, True)
    c = a.y[0, -1]/b.y[0, -1]
    ra, rb = np.linspace(1e-6, 1, 20001), np.linspace(1, 25, 60001)
    A, B = a.sol(ra), c*b.sol(rb)
    n = lambda s: np.trapezoid(A[0]**2 + s*A[1]**2, ra) + np.trapezoid(B[0]**2 + s*B[1]**2, rb)
    return E, n(-1)/n(1)


E, Om = ball()
row('atoms-levels', 'E/m, ball of charge', '0.464', E)
row('atoms-levels', 'O, ball of charge', '0.486', Om)
# p:joined-pairs
d1 = 1 - math.sqrt(1 - AL**2)
d0 = 0.5 - math.sqrt(0.25 - AL**2)
row('joined-pairs', 'hydrogen, binding with delta', '5e-5', 2*d1)
row('joined-pairs', 'positronium, binding with delta', '1.1e-4', 2*d0)
g2 = integrate.quad(lambda k: k*2*pi*math.exp(-k*k), 0, 50)[0]/pi
e2 = integrate.quad(lambda k: k*4/(1 + k*k)**2, 0, np.inf)[0]/pi
row('joined-pairs', 'photons of a bell curve', '1', g2)
row('joined-pairs', 'photons of exp(-|t|), 2/pi', '0.6366', e2)
# p:atoms-pair
mp = MP
mu = mp/(1 + mp)
f = lambda n: AL**6*mu**3/(1 + mp)**2


def M71(m1, m2, x):
    return math.sqrt(m1*m1 + m2*m2 + 2*m1*m2*x)


mp_.mp.dps = 40


def lev(n, j, fm):
    a = mp_.mpf(1)/mp_.mpf(AINV)
    m1, m2 = mp_.mpf(1), mp_.mpf(MP)
    d = j - mp_.sqrt(j*j - a*a)
    x = 1/mp_.sqrt(1 + (a/(n - d))**2)
    m = m1*m2/(m1 + m2)
    if fm == 1:
        return mp_.sqrt(m1**2 + m2**2 + 2*m1*m2*x)
    return m1 + m2 + m*(x - 1) - (m*(x - 1))**2/2/(m1 + m2)


hz = MEEV/HBAR/2/pi
D = [(lev(2, 1, k) - lev(1, 1, k))*mp_.mpf(hz) for k in (1, 2)]
row('atoms-pair', 'two formulas for the 1S-2S line, Hz', '0.3', abs(float(D[0] - D[1])))
# p:atom-as-pair, the entropies
S = -math.log2(64*pi) + 4*integrate.quad(lambda k: 4*pi*k*k*8/pi**2/(1 + k*k)**4*math.log2(1 + k*k), 0,
                                         np.inf)[0]
row('atom-as-pair', 'entropy constant of the pair of places', '4.46', -S)
a0 = HBAR*CL/(AL*MEEV)
row('atom-as-pair', 'Bohr radius in roots of an area a', '2e24', a0/LP/math.sqrt(4*ln2))
row('atom-as-pair', 'bits in a cubic centimeter', '78', math.log2(1e-6/a0**3) + S)
row('atom-as-pair', 'bits left after green light (one wavelength, 520 nm)', '35', math.log2(520e-9**3/a0**3)
    + S)
# hyperfine splitting, eV
MU = 5.8743250e-6
row('atom-as-pair', 'hyperfine splitting, micro-eV', '5.9', 1420405751.768*2*pi*HBAR*1e6)
row('atom-as-pair', "temperature of the spins' entanglement, K", '0.062',
    1420405751.768*2*pi*HBAR/KB/math.log(3))
# the pairs in a gas: S(proton) - S(pair) = h(mu_p K - k) - h(K), in units 1/a0; and the limit B/3
B = 0.5*AL**2*MEEV*mp/(1 + mp)
s2 = (mp + 1)*MEEV*KB*300*a0**2/(HBAR*CL)**2
r = np.linspace(0, 40, 8001)
k = np.linspace(0, 40, 8001)
# characteristic function
ch = np.exp(-r)*(1 + r + r*r/3)*np.exp(-r*r*s2*(mp/(1 + mp))**2/2)
P = np.array([np.trapezoid(r*r*ch*np.sinc(q*r/pi), r) for q in k])/(2*pi**2)
P = np.maximum(P, 1e-300)
hc = -np.trapezoid(4*pi*k*k*P*np.log2(P), k)
hK = 1.5*math.log2(2*pi*math.e*s2)
row('atom-as-pair', 'bits for each atom at 300 K', '0.37', hc - hK, note='h of the proton less h of the atom')


def gain(T):
    s = (mp + 1)*MEEV*KB*T*a0**2/(HBAR*CL)**2
    # first order in both, nats
    return 1.5*(1/3/s) - 3/(1 + mp)


T0 = optimize.brentq(gain, 1e2, 1e9)
row('atom-as-pair', 'highest temperature over the binding energy, 1/3', '0.333', KB*T0/B, within=2)
# center fixed to a tenth of a Bohr radius (each axis): Gaussian state of the center, reduced state of one body
g = np.linspace(-0.5, 0.5, 21)
sg = 0.1
x = np.array(np.meshgrid(g[::2], g[::2], g[::2])).reshape(3, -1).T
w = np.exp(-(x**2).sum(1)/4/sg**2)
dd = np.sqrt(((x[:, None] - x[None])**2).sum(-1))
rho = w[:, None]*w[None]*np.exp(-dd)*(1 + dd + dd*dd/3)
ev = np.linalg.eigvalsh(rho/np.trace(rho))
ev = ev[ev > 1e-14]
sv = -(ev*np.log2(ev)).sum()
bound('atom-as-pair', 'bits with the center fixed to a tenth of a Bohr radius', '0.1', sv)
row('atom-as-pair', 'half of the flux passes farther out than', '0.87', math.sqrt(3)/2)


def inside():
    # joint energy of opposite unit charges at z=+-1/2 inside the ball of radius 1/2, units alpha/b
    h = lambda c, r: -(1/(4*pi))*2*pi*r*r*(r*r - 0.25)/((r*r + 0.25)**2 - (r*c)**2)**1.5
    return 2*integrate.dblquad(h, 0, 0.5, 0, 1, epsabs=1e-6)[0]


row('atom-as-pair', 'joint energy inside the ball, (pi-2)/4', '0.2854', inside(), within=3)
row('atom-as-pair', 'R^2 K^2 for the two nuclei of H2, without the correlation of the electrons', '5.2',
    2.127*2*1.1745, within=4, note='mean square distance 2.127, kinetic energy 1.1745, published; the correlation '
    'of the two electrons adds about 0.2')
# p:atoms-numbers
A_, M_ = 137.035999177, 1836.152673426
RINF = 10973731.568157*CL


def line(ai, mr, plus=0):
    a = mp_.mpf(1)/mp_.mpf(ai)
    m2 = mp_.mpf(mr)
    E = []
    for n in (1, 2):
        d = 1 - mp_.sqrt(1 - a*a)
        x = 1/mp_.sqrt(1 + (a/(n - d))**2)
        E.append(mp_.sqrt(1 + m2**2 + 2*m2*x) - 1 - m2)
    # in units of the Rydberg constant
    return (E[1] - E[0])*2/a**2


nu = 2466061413187018
row('atoms-numbers', '(11/48) alpha^2', '1.22e-5', 11/48*AL**2)
L0 = float(line(A_, M_)*mp_.mpf(RINF))
row('atoms-numbers', 'left for the Lamb shifts, MHz', '7128', (L0 - nu)/1e6)
sh = float((line('137.03599918956616', '1836.1526734369397') - line('137.035999177',
        '1836.152673426'))/line('137.035999177', '1836.152673426'))
row('atoms-numbers', 'move of the line with our constants', '1.0e-15', sh,
    note='Eq. (71) alone; the loops, as alpha^3, add %.2e'%(3*(1 - 137.035999177/AINV)*7127e6/nu))
row('atoms-numbers', 'measured error of the line', '4.5e-15', 11/nu)
mp4 = 5.5856946893
F = lambda ai, mr, g: 4/3*g*(1/ai)**4*(mr/(1 + mr))**3/mr*MEEV/HBAR/2/pi
hf = 1420405751.768
row('atoms-numbers', 'hyperfine line, leading order low by', '-1.1e-3', F(A_, M_, mp4)/hf - 1)
row('atoms-numbers', 'with a_e, high by', '5.6e-5', F(A_, M_, mp4)*(1 + 1.15965218e-3)/hf - 1)
row('atoms-numbers', 'size of the proton', '-4e-5', -2*AL*(mp/(1 + mp))*1.045/(HBARC/MEEV*1e6))
row('atoms-numbers', 'speed and loops', '-1.6e-5', AL**2*(1.5 + ln2 - 2.5))
row('atoms-numbers', 'line with the lattice moment, MHz', '1409', hf/1e6*2.77/(mp4/2))
row('atoms-numbers', 'its error, from the unrounded 0.0557', '28', hf/1e6*0.0557/(mp4/2))
row('atoms-numbers', 'its difference', '-0.8%', 2.77/(mp4/2) - 1)
W = AL**4*MEEV/HBAR/2/pi/1e9
row('atoms-numbers', 'positronium, leading, GHz', '204.387', 7/12*W)
fc = 1 - AL/pi*(32/21 + 6/7*ln2)
row('atoms-numbers', 'first correction', '0.99508', fc)
row('atoms-numbers', 'corrected, GHz', '203.381', 7/12*W*fc)
row('atoms-numbers', 'the other measurements low by, sigma', '2.5',
    (203.3942 - 203.38865)/math.hypot(0.0021, 0.00067))
w = [1/0.0021**2, 1/0.00067**2]
m = (203.3942*w[0] + 203.38865*w[1])/sum(w)
chi = w[0]*(203.3942 - m)**2 + w[1]*(203.38865 - m)**2
row('atoms-numbers', 'mean of all, GHz', '203.3892', m)
row('atoms-numbers', 'its error widened', '0.0016', math.sqrt(chi/sum(w)))
row('atoms-numbers', '2 3S1 to 2 3P0, less by', '0.015%', 2.77/18501.02)
row('atoms-numbers', 'printed uncertainties', '4.2', 2.77/0.66)
row('atoms-numbers', 'with 4 MHz more', '-0.7', -2.77/math.hypot(0.66, 4))
row('atoms-numbers', '4 MHz over the published error', '6', 4/0.66)
import ours as _u  # the totals with the published error alone
from comparison.values import FURTHER
_o = _u.Ours()
_e = math.hypot(0.57, 0.323)
_l = [x._replace(sigma=(x.ours - x.measured)/_e) if x.key == 'Ps_2S2P0' else x
      for x in _u.compare.lines(_o.values, _o.uncertainty())]
_g = next(x.group for x in _l if x.key == 'Ps_2S2P0')
_a = _u.compare.total([x for x in _l if x.group == _g], _o.values)
_f = _u.compare.total([x for x in _l if x.group in _u.LISTS[FURTHER]], _o.values)
row('atoms-numbers', 'the published error', '0.66', _e)
row('atoms-numbers', 'by it alone, chi-squared of the atoms', '24', _a[0])
row('atoms-numbers', 'its p', '0.004', _a[2])
row('atoms-numbers', 'by it alone, chi-squared of the further values', '261', _f[0])
Z = 92
x = Z*AL
row('atoms-numbers', 'uranium, binding, keV', '132.28', MEEV*(1 - math.sqrt(1 - x*x))/1e3)
row('atoms-numbers', 'angle, degrees', '42', math.degrees(math.asin(x)))
row('atoms-numbers', 'bound by less', '0.35%', 460.2/(MEEV*(1 - math.sqrt(1 - x*x))))
row('atoms-numbers', 'computed rest, eV', '265.3', 463.8 - 198.5)
row('atoms-numbers', 'measured rest, eV', '261.7', 460.2 - 198.5)
row('atoms-numbers', 'root of m_e/m_p against 67/2871, ppm', '9', abs(math.sqrt(1/mp)/(67/2871) - 1)*1e6)
row('atoms-numbers', 'the latest m_p/m_e below ours, sigma', '0.5', (mp - 1836.152673414)/47e-9)
row('atoms-numbers', 'the same, percent', '1e-9%', (mp - 1836.152673414)/mp)


# p:reactions
def heis(n):
    H = np.zeros((2**n, 2**n))
    for i in range(n):
        j = (i + 1)%n
        for s in range(2**n):
            bi, bj = s >> i & 1, s >> j & 1
            H[s, s] += -0.5 if bi != bj else 0
            if bi != bj:
                H[s ^ 1 << i ^ 1 << j, s] += 0.5
    return np.linalg.eigvalsh(H)[0]


for n, p in ((4, '50%'), (6, '43%')):
    row('reactions', f'gain of a ring of {n} spins', p, -heis(n)/(n/2) - 1)
for p, gap, gain_ in ((2, '0', '0%'), (3, '1.00', '33%'), (4, '0', '21%'), (5, '0.62', '29%')):
    c = [2*abs(math.cos(pi*j/p)) for j in range(p)]
    row('reactions', f'gap of p={p}', gap, min(c))
    row('reactions', f'gain of p={p}', gain_, sum(2*q for q in c)/(2*p) - 1)

def _mean(rho, a=1836.152673426, s=32e-9, b=1836.152673414, t=47e-9):
    """the mean of two values with the correlation rho, by the inverse of their covariance, and its error."""
    d = s*s + t*t - 2*rho*s*t
    return a + (b - a)*(s*s - rho*s*t)/d, s*t*((1 - rho*rho)/d)**0.5


row('atoms-numbers', 'uranium, the rest, more by', '1.4%', 265.3/261.7 - 1)
row('atoms-numbers', 'uranium, the whole shift, more by', '0.8%', 463.8/460.2 - 1)
row('atoms-numbers', 'CODATA m_p/m_e below ours, sigma', '0.3', (mp - 1836.152673426)/32e-9)
row('atoms-numbers', 'm_p/m_e, mean at a correlation of 0.5', '1836.152673424', _mean(0.5)[0])
row('atoms-numbers', 'its error', '31e-9', _mean(0.5)[1])
row('atoms-numbers', 'below ours, sigma', '0.4', (mp - _mean(0.5)[0])/_mean(0.5)[1])
row('atoms-numbers', 'm_p/m_e, mean of two independent', '1836.152673422', _mean(0)[0])
row('atoms-numbers', 'its error', '26e-9', _mean(0)[1])
row('atoms-numbers', 'below ours, sigma', '0.6', (mp - _mean(0)[0])/_mean(0)[1])
row('vacuum-pairs-body', 'muonium, the slower clock', '6e-10', AL**2/206.7682849**2/2)
row('vacuum-pairs-body', 'muonium, into two neutrinos', '7e-12', 48*pi*AL**3/206.7682849**3)
close()
