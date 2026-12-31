"""Sec. S30, Horizons: black holes, how a horizon settles, the rules of the closed measurement and their alternatives,
and open space."""
import math

import numpy as np
from scipy import integrate, special
from scipy.optimize import brentq
from scipy.special import lambertw

from ours import (
    AINV, AL, CL, CLOSED, DENSITY, EV, GEV, GN, HBAR, HBARC, HJ, KB, LNT, LP, MEEV, MP, MPLANCK, our, OWN, YEAR)
from ledger import close, row
from plateau import AS0, dens, JEND, MPR, NS0, roll, theta, tilt


pi, ln, a = math.pi, math.log, AL
SUN = 1.32712440018e20
Ms = SUN/GN
A1 = 4*LNT*LP**2
Mb = OWN['Ma']*GEV
KJ = 1.380649e-23
N1 = 16*pi*(SUN/CL**2)**2/A1
T1 = HJ*CL**3/(8*pi*SUN)/KJ
T1e = T1*KB
row('horizon-acts', 'bits of a solar mass', '1.5e77', N1)
row('horizon-figure', 'its temperature, K', '6.2e-8', T1)
b = pi/3
I = [special.gamma((k + 1)/4)/4*b**(-(k + 1)/4) for k in range(9)]
mom = lambda n: sum(math.comb(n, k)*I[k]*I[n - k] for k in range(n + 1))
row('horizon-acts', "a sphere's cut, second term", '0.14', mom(6)/mom(4)/18)
row('horizon-acts', 'bits that an electron adds', '1.4e17', MEEV/T1e/LNT)
kerr = lambda M, s: N1*M*M*(1 + math.sqrt(1 - s*s))/2
row('horizon-acts', 'GW250114 added, bits', '2e80', kerr(62.7, 0.68) - N1*(33.6**2 + 32.2**2))
row('settling', 'its pairs', '5.2e80', kerr(62.7, 0.68))
q = math.sqrt(1 - 0.68**2)
TK = T1/62.7*2*q/(1 + q)
row('settling', 'its temperature, K', '8.3e-10', TK)
wR, wI = 1.5251 - 1.1568*(1 - 0.68)**0.1292, None
Qf = 0.7 + 1.4187*(1 - 0.68)**(-0.4990)
wI = wR/2/Qf
tM = 62.7*SUN/CL**3
row('settling', 'ringing, Hz', '270', wR/2/pi/tM, within=2.5)
row('settling', 'its time, ms', '1.9', tM/wI/2*1e3)
hot = 1 - 2*0.68/(2*(1 + q))/wR
row('settling', 'share left for new pairs', '0.16', 0.63*hot)
row('settling', 'gain, pairs', '2.8e78', 0.013*0.63*hot*62.7*Ms*CL**2/(KJ*TK*LNT), within=2)
row('settling', 'gain, percent, from the printed pairs', '0.5%', 2.8e78/kerr(62.7, 0.68))
row('four-laws', "electron's charge over its mass, 10^21", '2e21', math.sqrt(AL)*MPLANCK*1e9/MEEV)
row('four-laws', 'extremal by Lambda, suns', '1e22', 1.103e-52**(-0.5)/3/(SUN/CL**2), within=1.3)
dS = CLOSED['relic_entropy']
row('settling', 'a relic, pairs', '43.6', dS/LNT)
row('settling', "temperature of inflation's horizon, K", '3.8e24', CLOSED['H_end']*Mb*1e9/2/pi/KB)
row('settling', 'm_X over H_e', '4.8', CLOSED['relic']/CLOSED['H_end'])
row('settling', 'time, s', '1.1e-37', HBAR/(3*CLOSED['H_end']*Mb*1e9))
La = CLOSED['G_Lambda']*4*LNT*(Mb*1e9/(HBAR*CL))**2
ht = CL*math.sqrt(La/3)
Gy = 1e9*YEAR
row('settling', 'temperature of the final horizon, K', '2.2e-30', HBAR*ht/2/pi/KB)
row('settling', 'bodies thin, 10^9 years', '5.9', 1/(3*ht)/Gy)
row('settling', 'light thins', '4.4', 1/(4*ht)/Gy)
row('settling', 'its pairs', '4.8e122', 2**CLOSED['log2_Nt'])
x = math.exp(-3*ht*13.81*Gy)
row('settling', 'x today', '0.094', x)
Msu = Ms*CL**2/EV
row('settling', 'pairs held back by a sun', '8.5e99', 2*pi*Msu/(HBAR*ht*LNT))
ef = 2/3*(AINV + ln(134))
row('settling', 'e-folds to one pair', '95', ef)
row('settling', 'the same, 10^12 years', '1.7', ef/ht/Gy/1e3)
OL, Or = DENSITY['ob'] and 0.6846, 4.18e-5/0.673**2
Hm = lambda s: math.sqrt(OL + (1 - OL - Or)/s**3 + Or/s**4)
H0m = lambda s: math.sqrt(OL + (1 - OL)/s**3)


def at_time(H, t):
    f = lambda s: integrate.quad(lambda y: 1/y/H(y), 1e-9, s, limit=300)[0] - t
    return brentq(f, 1e-3, 2)


h0t = 13.81*Gy*67.3e3/3.0856775814914e22
for t, p in ((1.0, '0.03%'), (0.5/13.81, '0.5%')):
    row('settling', f'count higher with light, at {t:.3f} of today', p,
        1/Hm(at_time(Hm, h0t*t))**2/(1/(OL/math.tanh(1.5*math.sqrt(OL)*h0t*t)**2)) - 1, within=1.2)
row('settling', 'relics carried off in an e-fold', '95%', 1 - math.exp(-3))


def left(m, N=40):
    X = 0.0
    for k in range(N):
        X += 1
        n = N + k + 1
        X -= m*2*X*(X - 1)/n/(n - 1)
    return X


row('what-act-rule-fixes', 'bits left, one swap at each step', '33', left(1), within=1, note='means only')
row('what-act-rule-fixes', 'five swaps', '21', left(5), within=1.5)
row('what-act-rule-fixes', 'bits to say who is swapped', '2e79', N1/2*math.log2(N1/math.e))
for s, p in ((0.5, '0.25%'), (1.0, '3.5%')):
    row('black-hole-log', f'spin of the ends at {s} of the greatest', p,
        2*s**2*LNT/(2*pi*(1 + math.sqrt(1 - s*s)))**2)
g = special.gammaln
lc = lambda N: g(N + 1) - 2*g(N/2 + 1) - ln(N/2 + 1) - N*LNT
lb = lambda N: g(N + 1) - 2*g(N/2 + 1) - N*LNT
row('black-hole-log', "singlets' constant", '2e-6', abs(lc(1e6) + 1.5*ln(1e6) - ln(2**1.5/math.sqrt(pi))),
    within=0.6)
row('black-hole-log', 'slope, from 10^5 to 10^6', '-1.499991', (lc(1e6) - lc(1e5))/ln(10))
row('black-hole-log', 'slope at J_z=0, the same', '-0.499999', (lb(1e6) - lb(1e5))/ln(10))
row('black-hole-log', 'multiplets of J = root N, over 2J + 1 singlets', '0.135',
    math.exp(g(5e5 + 1) + g(5e5 + 2) - g(5e5 - 999) - g(5e5 + 1002)))
loc = lambda s, v, w: (2*s - 26*v + 7*w)/90
for v, p, w in ((loc(0, 1, 0), -13/45, 'photon'), (loc(0, 1, 1), -19/90, 'two neutrinos'),
                (loc(0, 1, 1.5), -31/180, 'three'), (loc(4, 12, 22.5), -293/180, 'every species'),
                (loc(0, 1, 0) - 2, -103/45, 'singlets, by mass'), (212/45 - 3, 77/45, "Sen's")):
    row('black-hole-log', f'local term, {w}', f'{p:.5f}', v)
rh = 2*SUN/CL**2
row('black-hole-log', 'correction, a solar mass', '-25', -13/45*ln(rh/math.sqrt(A1)))
row('black-hole-log', 'over A/4G', '2e-76', 13/45*ln(rh/math.sqrt(A1))/(N1*LNT))
mm = [y*MEEV for y in OWN['nu']['m']]
row('black-hole-log', 'wave of the third neutrino, um', '4', HBAR*CL/mm[2]*1e6)
r = brentq(lambda r: math.sqrt(r*(r - 1)) + math.acosh(math.sqrt(r)) - 0.5, 1.0001, 2)
row('horizon-figure', 'cut at half a radius', '1.13', r*r)
row('horizon-figure', "flat space's", '2.25', 1.5**2)
# p:closed-read-rules: home and outside
W, U = 67**2, 2.0**CLOSED['log2_Nt']
row('closed-read-rules', 'bits that record the ways', '12.1', math.log2(W))
row('closed-read-rules', 'bits of the final horizon measured at once', '407.5', CLOSED['log2_Nt'])
row('closed-read-rules', 'share outside at 10^6 pairs', '0.996', 1e6/(1e6 + W))
row('closed-read-rules', 'the photon has left', '0.02', a/2*ln(1e6/W))
row('closed-read-rules', 'around a muon', '0.52', 1e6/(1e6 + 963**2))
row('closed-read-rules', 'chances with returns', '1.02', 1 + a/2*ln(1 + W/4/pi))
row('closed-read-rules', 'the lack', '9e-120', W/U)
row('closed-read-rules', 'Lambda smaller by a first wave', '0.28%', 4*pi/W)
t0 = theta()
row('closed-read-rules', '100 theta with a first wave', '-0.0002', theta(1 - 4*pi/W) - t0)
row('closed-read-rules', 'without the inner spheres', '-0.0007', theta(0.99) - t0)
row('closed-read-rules', 'Lambda with 39 places', '3', (67/39)**2)
row('closed-read-rules', 'turn while light goes to the start', '1e-21', math.sqrt(W/4/pi)/OWN['Ma'])
row('closed-read-rules', 'dock of a muon', '14', 963/67)
row('closed-read-rules', 'paths from the first wave', '332', (W + 4*pi)/(1 + 4*pi))
row('closed-read-rules', 'the 172 records, ways', '319', 79 + 2*48 + 3*42 + 6*3)
row('closed-read-rules', 'ways, muon over electron', '206.587', (963/67)**2)
row('closed-read-rules', 'ways at each insertion', '67.1', 67*math.sqrt(1.0690/1.067))
row('closed-read-rules', 'neutrinos with a shared weight, lighter', '70', (67/8)**2)
row('closed-read-rules', 'counts of the leptons', '3509', (3969/67)**2)
row('closed-read-rules', 'one place more at home, parts in 10^4', '2', 1e4/W)
row('closed-read-rules', 'to a part in', '5e9', JEND)
row('closed-read-rules', 'electron at the price', '5e-6', W/31104**2)
row('closed-read-rules', 'zero at the price', '5e18', JEND*31104**2)
row('closed-read-rules', "a last proton's photon", '0.97', 1 - a*ln(2871/67))
A, n, _ = tilt(36.0)
row('closed-read-rules', 'A_s with the root', '0.41', A)
row('closed-read-rules', 'Lambda with unlike ways', '1.5%', 67/66 - 1)
A, n, _ = tilt(36/35.0)
row('closed-read-rules', 'A_s with unlike ways', '2.105', A)
D = 1.04066
row('closed-read-rules', 'the angle with unlike ways, sigma', '+1.6',
    (our('theta_MC') + theta(67/66) - t0 - D)/0.00024)
row('closed-read-rules', 'ours, sigma', '-2.8', (our('theta_MC') - D)/0.00024)
row('closed-read-rules', 'tie of unlike pairs, bits', '0.02', math.log2(67/66))
row('closed-read-rules', 'like pair in the masses', '1.0000000005', 1
    + (1836.1526734241/MP - 1)/(1/2871 - 1/67), within=1.1)
row('closed-read-rules', 'its error, 10^-10', '12', 3.2e-8/MP/(1/67 - 1/2871)*1e10)
row('closed-read-rules', 'start by the measured Lambda', '0.99', 4426/4489)
ql = ln(tilt(1.3)[0]/tilt(1/1.3)[0])/ln(1.69)
dev = -ln(2.1115/AS0)/ql/ln(1296)
f = lambda n, **k: dens(n, **k)
row('closed-read-rules', 'omega_b with 16 placements', '0.030', dens(16)[0])
row('closed-read-rules', 'running coupling, power of ten', '6.28', 2*(AINV - 129.8)/ln(10), within=1)
row('closed-read-rules', 'a W alone, 1/', '30', OWN['s2']*127.918)
row('closed-read-rules', 'near its mean by chance', '7e-5', 2e-4/math.e)
row('closed-read-rules', 'level one half', '59.5', AINV/ln(10))
row('closed-read-rules', 'independent tries', '36.5', 2*(1 - LNT)*AINV/ln(10))
row('closed-read-rules', 'one try an e-fold', '36.8', 2*(AINV + LNT/ln(1 - a))/ln(10))
row('closed-read-rules', 'one wave more, Lambda', '7.4', math.e**2)
row('closed-read-rules', 'between charges, 10^-10', '0.9', (AINV/137.035999177 - 1)*1e10)
row('closed-read-rules', 'its error', '1.5', 21e-9/137.036*1e10)
row('closed-read-rules', 'passages on the plateau, by A_s', '0.98', (2.1115/AS0)**(-1/ql) if ql > 0
    else (2.1115/AS0)**(-1/ql))
row('closed-read-rules', 'on the path', '1.00005', 1 - a/2*ln(4426/4489))
row('closed-read-rules', 'for the neutrinos', '1.002', 1.0690/1.067)
row('closed-read-rules', 'overlap after a radian', '0.96', 2*math.sin(0.5))
row('closed-read-rules', 'growing chances end after', '84.97',
    (-(a - a*a) + math.sqrt((a - a*a)**2 + 4*a*a))/(2*a*a))
ws = [w/31104 for w, k in ((1, 79), (math.sqrt(2), 48), (math.sqrt(3), 42), (math.sqrt(6), 3))
      for _ in range(k)]
row('closed-read-rules', 'each record on the rest', '137.53', 1/(1 - math.prod(1 - w for w in ws)))
row('closed-read-rules', 'moments of a slot, c', '-0.00002', (1836.1526734241/MP - 1)/(2*a**3/3), within=1.5)
row('closed-read-rules', 'state with alpha after none', '0.797', 1/(1 + 35*a))
row('closed-read-rules', 'the 35 count as', '27.9', 35/(1 + 35*a))
row('closed-read-rules', 'G smaller by', '1.2e3', math.exp(35 - 35/(1 + 35*a)))
X = a/(1 - a**3)**2
h = X/(1 - 35*X)
row('closed-read-rules', 'first flight', '0.00980', h)
row('closed-read-rules', 'second', '0.00970', h*(1 - h))
row('closed-read-rules', 'waves an octave apart', '0.45', math.sqrt(2)/pi)
row('closed-read-rules', "QED's number, power of ten", '67.9', 2*(pi/2/a - AINV)/ln(10))
row('closed-read-rules', 'on e-folds of area', '25.5', abs(2*(pi/4/a - AINV)/ln(10)), within=0.6)
turn = 2/pi*(1/math.tanh(1) - 1)
row('closed-read-rules', 'soft photons of one turn by one unit, over alpha', '0.199', turn)
row('closed-read-rules', 'with it, power of ten', '478', 2*(1/turn/a - AINV)/ln(10))
row('closed-read-rules', 'with it on e-folds of area', '180', 2*(1/turn/2/a - AINV)/ln(10))
row('closed-read-rules', 'both states weigh, omega_b', '0.0217', dens(12, w=2)[0])
row('closed-read-rules', 'both states weigh, the ratio', '2.53', dens(12, w=2)[1], within=0.6)
row('closed-read-rules', 'one state in both, the ratio', '2.66', dens(12)[1]/2)
row('closed-read-rules', 'at the closing alone', '1.27', dens(12, w=2)[1]/2)
hb = lambda x: -x*math.log2(x) - (1 - x)*math.log2(1 - x)
tie = [12*hb(n/12) - math.log2(math.comb(12, n)) for n in range(2, 12)]
row('closed-read-rules', 'tied outcomes, least', '1.4', min(tie))
row('closed-read-rules', 'tied outcomes, most', '2.1', max(tie))
row('closed-read-rules', 'one of twelve drawn', '1.38', 12*hb(1/12) - math.log2(12))
for n, p in ((6, '0.0109'), (5, '0.0090'), (1, '0.0017')):
    row('closed-read-rules', f'omega_b with {n} closings', p, dens(n)[0])
o36 = lambda z: dens(12, w=z)[0]
row('closed-read-rules', 'each bit at all twelve', '0.0198', dens(12, w=12)[0])
row('closed-read-rules', "the relic's 36^2 ways again", '0.016', dens(12, w=1296)[0])
A, n, _ = tilt(1/12)
row('closed-read-rules', 'A_s with the 12 in the measurement', '7.2', A)
Ne = 4*pi/CLOSED['H_end']**2
row('closed-read-rules', 'tie by shared bits', '4e-13', 66/Ne)
row('closed-read-rules', 'zero with a height of one bit', '8e4', math.sqrt(4*JEND/pi))
row('closed-read-rules', 'chance of a bit', '4e-9', 12/3e9)
row('closed-read-rules', 'all twelve with a try at each bit', '0.004', (1 - 1/math.e)**12)
row('closed-read-rules', 'thinned since the pivot, e to', '163', 3*54.43)
rr = roll()
H0 = rr.H0*MPR/CLOSED['H_end']
Hs = tilt()[2]['H']
row('closed-read-rules', 'H at the pivot over the end', '1.048', Hs)
row('closed-read-rules', 'horizon of the least plateau, bits', '1.48e14', Ne/Hs**2, within=0.6)
row('closed-read-rules', 'lower far up by', '9%', 1 - 1/Hs**2)
row('closed-read-rules', 'cells joining in an e-fold', '6e20', 4*pi/CLOSED['H_end']**3)
row('closed-read-rules', 'too many relics, 10^19', '5e19', 4*pi/CLOSED['H_end']**3/12)
row('closed-read-rules', 'one chance a bit', '1e13', Ne/12)
row('closed-read-rules', 'closings by omega_c', '0.999',
    (0.1193/DENSITY['oc'])**(1/(ln(dens(12.1)[0]*dens(12.1)[1]/(dens(12)[0]*dens(12)[1]))/ln(12.1/12))))
row('closed-read-rules', 'units by A_s', '1.02', (2.1115/AS0)**(1/ql))
row('closed-read-rules', 'chances with a try an e-fold', '1e-11', 2*54*math.exp(-dS), within=0.6)
row('closed-read-rules', 'chance of a unit', '1.9e-10', 1296*CLOSED['relic']**2/4/pi)
V0 = 3*rr.H0**2
mu = rr.H0*math.sqrt(JEND)/pi
sp = rr.s
u = np.array([sp.sol(N) for N in np.linspace(5, rr.N1, 200001)])
eps = 0.5*u[:, 1]**2
k = int(np.argmax(eps >= 1))
j = lambda ph, lnH: (pi*ph)**2/np.exp(2*lnH)
Np = tilt()[2]['N']
w = sp.sol(rr.N1 - Np)
row('closed-read-rules', 'units at the pivot, over a full relic', '1000', j(w[0], w[2])/JEND, within=200)
row('closed-read-rules', 'at the stop', '2.6', (u[k, 0]/mu)**2)
z1 = math.sqrt(4*JEND*1296/pi/Ne)
row('closed-read-rules', 'zero with one pair to a unit, at 1.995 times H', '0.47', 1.995*z1)
row('closed-read-rules', 'the same at 1.22 times', '0.29', 1.22*z1)
row('closed-read-rules', 'one unit on 4 pi bits, M_a', '0.32', math.sqrt(4/pi/4/pi))
row('closed-read-rules', 'one unit on one bit', '1.13', math.sqrt(4/pi))
m = CLOSED['relic']*Mb
rX = HBARC*1e-18/m
Mh = rX*CL**2/2/GN*1e3
row('closed-read-rules', 'black hole of radius 1/m_X, g', '13.5', Mh)
row('closed-read-rules', 'share of that energy', '4%', (CLOSED['H_end']/CLOSED['relic'])**2)
s_ = 0.9
row('closed-read-rules', 'ticks alone, share 0.9: the ratio', '12%', dens(12, w=s_)[1]/dens(12)[1] - 1,
    within=1)
row('closed-read-rules', 'A_s', '5%', tilt(s_)[0]/AS0 - 1)
row('closed-read-rules', 'Lambda', '11%', 1/s_ - 1)
row('closed-read-rules', 'a relic every time, too many', '7e12', math.exp(dS)/2)
f = lambda y: 2*y + ln(pi/LNT**2) - 8*pi*CLOSED['relic']/(4*LNT)*math.exp(y) - ln(12)
y = brentq(f, 13, 16)
row('closed-read-rules', 'black hole whose bits close, g', '31', math.exp(y)*Mb*1.78266192e-24)
vv = (4.812/4/pi**2)**1.5*4*pi/3
row('closed-read-rules', 'states of motion of a gas', '0.18', vv)
row('closed-read-rules', 'the ratio with them', '0.95', dens(12)[1]*vv)
sc = 1.0
# the gas at the horizon that it brings: (m/H)^{3/2}
for _ in range(30):
    q_ = dens(12, w=vv*sc)
    sc = q_[2]**(-1.5)
row('closed-read-rules', 'in the weight too', '6.1', q_[1]*vv*sc)
row('closed-read-rules', 'omega_b', '0.0249', q_[0])
row('closed-read-rules', "zero for matter's weight", '2e4', math.sqrt(4*JEND/pi/24))


def heat(mG):
    m = mG/Mb
    d = float(-2*lambertw(-math.sqrt(12*pi/4)*m, -1).real)
    H = 2*pi*m/d
    return H*Mb, 4*pi/H**2, (90*(H*MPR)**2/pi**2/106.75)**0.25*Mb


for mG, p, w in ((OWN['Mt']*GEV, '3e9', 'top'), (GEV, '5e6', 'electron'),
                 (mm[2]*1e-9, '1e3', 'heaviest neutrino')):
    row('closed-read-rules', f'heat at the price of the {w}, GeV', p, heat(mG)[2])
row('closed-read-rules', "H at the top's price, GeV", '13', heat(OWN['Mt']*GEV)[0])
row('closed-read-rules', 'its bits', '4e36', heat(OWN['Mt']*GEV)[1])
row('reading-closedreads', 'sphere of 67^2 pairs, links', '19', math.sqrt(W/4/pi))
GL = CLOSED['G_Lambda']
row('reading-closedreads', 'G Lambda, percent', '-1.4%', GL/2.88e-122 - 1)
row('reading-closedreads', 'with DESI, sigma', '-4.0', (GL*1e122 - 2.991)/0.038)
row('reading-closedreads', 'the same, percent', '-5%', GL/2.991e-122 - 1)
row('reading-closedreads', 'm_X root G', '8.045e-7', 1/864**2/math.sqrt(4*LNT))
row('reading-closedreads', 'H_e over M_P', '8.38e-7', CLOSED['H_end']/MPR)
for v, e, p, w in ((0.9649, 0.0042, '+1.8', '+0.78%'), (0.9679, 0.0033, '+1.4', '+0.47%'),
                   (0.9744, 0.0029, '-0.7', '-0.2%')):
    row('reading-closedreads', f'n_s against {v}', p, (NS0 - v)/e)
    row('reading-closedreads', 'the same, percent', w, NS0/v - 1)
row('reading-closedreads', 'the angle against another group', '-3.5', (our('theta_MC') - 1.04073)/0.00021)
row('reading-closedreads', 'the same, percent', '-0.070%', our('theta_MC')/1.04073 - 1)
row('cosmo-open', 'horizons to a relic', '6e11', math.exp(dS)/24)
Rr = 14.1e3*3.0857e24
row('cosmo-open', 'relics that we see at the end', '4e67', DENSITY['oc']*1.05371e-5*4*pi/3*Rr**3/m, within=0.6)
row('cosmo-open', "units for the relic's measurement", '5e9', JEND)
row('cosmo-open', 'units for a tau, more than', '1e24', 4*pi*(OWN['Mt'] and (OWN['Ma']/OWN['Mt'])**2)/4455**2,
    within=1.2e3, note='the least is the top, 1.2e27')
row('cosmo-open', 'the angle, three e-folds before', '0.3%', 1.28*math.exp(-6))
row('cosmo-open', 'its errors', '14', 1.28*math.exp(-6)*1.04066/0.00024, within=0.6)
row('cosmo-open', 'five before', '0.006%', 1.28*math.exp(-10))
row('cosmo-open', 'its errors', '0.3', 1.28*math.exp(-10)*1.04066/0.00024)
ph = lambda x: x/MPR
mu2 = mu*mu
ef = lambda x: ph(x)**4/8/mu2 - ph(x)**2/4
row('cosmo-open', 'units five e-folds before', '4%', math.sqrt(66.6/61.6) - 1)
row('cosmo-open', 'units nine before', '7%', math.sqrt(70.6/61.6) - 1)
row('cosmo-open', 'e-folds for a factor of 3900, below nine', '8.3', ln(3900))
row('cosmo-open', 'one pair around all that we see, e-folds before', '16',
    ln(math.sqrt(4*pi)/(Hs*CLOSED['H_end'])))
row('cosmo-open', 'radius of one bit', '0.28', math.sqrt(1/4/pi))
row('cosmo-open', 'e-folds from 0.46 M_a', '1.1e3', ef(0.46))
row('cosmo-open', 'from 1.54 M_a', '1.4e5', ef(1.54))
row('cosmo-open', 'from 0.28 M_a', '160', ef(0.2835), within=12)
row('cosmo-open', 'one unit on 4 pi bits, e-folds', '260', ef(math.sqrt(1/pi**2)), within=12,
    note='slow roll; the start at rest adds some')
row('cosmo-open', 'as many units as bits, M_P', '3.4', math.sqrt(4/pi)/MPR)
row('cosmo-open', 'e-folds before the end', '4e4', ef(math.sqrt(4/pi)))
row('cosmo-open', "entropy of the throat's horizon", '1.02e14', Ne*LNT/(rr.H0*MPR/CLOSED['H_end'])**2,
    note='H far up is %.4f of that at the end'%H0)
row('cosmo-open', 'throat, bit lengths', '3.4e6', 1/(H0*CLOSED['H_end']))
row('cosmo-open', 'one cell for all that we see, e-folds before', '15.5',
    ln((4*pi/3)**(1/3)/(H0*CLOSED['H_end'])))
row('cosmo-open', 'pairs of quaternionic qubits', '28', 4*7)
row('cosmo-open', 'products', '36', 6*6)
close()
