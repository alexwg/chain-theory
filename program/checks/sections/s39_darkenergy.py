"""Sec. S39 Dark energy: the final horizon's count, what would raise H0, the clocks, the large numbers, a count
and a path, one ruler for G and Lambda, and the size of the final horizon.
"""
from math import asinh, exp, hypot, log, log10, pi, sinh, sqrt

import mpmath as mp
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq, minimize

from ledger import close, row
from ours import C, our
from skies import c, desi, dm, ESN, ETH, fit1, H0, Om, sky, SN, T, TH0, theta, w


P, D, Lx = c.P, C.DATA, log
s0 = w.sky
h = w.look['h']
H = 100*h
h2 = h*h
ME = C.GEV
Ma = w.p.Ma
Mg = Ma*ME
a0 = c.ALPHA
iA = 1/a0
mpe = c.PROTON
y = Ma/mpe
inv = w.HBARC/100
GYR = 3.15576e16
X = 67*exp(iA)/sqrt(4*pi)
tick = w.HBAR/Mg
TKEL = 2.7255
KEV = 8.617333262e-14
oL = s0.oL
mt = s0.b + s0.oc
mn = mt + s0.n(0.0)
zeta3 = c.Z3
row('nt-closed', 'ln N_t', '282.481', 2*Lx(67) + 2*iA)
row('nt-closed', 'log2 N_t', '407.5', c.LOG2_NT)
row('nt-closed', '2 ln 67', '8.409', 2*Lx(67))
row('nt-closed', '2/alpha(0)', '274.072', 2*iA)
row('nt-closed', 'entropy of the wave', '4.9', Lx(iA))
row('nt-closed', 'Omega_Lambda h^2', '0.3101', oL)
row('nt-closed', "e-folds of waves shorter than the electron's", '48', Lx(Ma) - Lx(sqrt(67**2/4/pi)))
for m0, e0, t, u in ((0.3145, 0.0066, '4426', '93'),):
    row('nt-closed', 'the remainder by the sky', t, 4489*oL/m0*1)
    row('nt-closed', 'its error', u, 4489*oL/m0*e0/m0)
    row('nt-closed', 'the first power by the sky', '66.53', 67*sqrt(oL/m0))
    row('nt-closed', 'its error', '0.70', 33.5*e0/m0*sqrt(oL/m0), unit=0.02)
hd, Od = 0.6817, 0.3027
oD = hd*hd*(1 - Od) - 4.2e-5
row('nt-closed', 'the remainder with DESI', '4297', 4489*oL/oD, unit=3)
row('nt-closed', 'ours in errors', '3.3', (4489 - 4297)/58)
row('nt-closed', 'the same, %', '4.5', 100*(4489/4297 - 1))
for t, v in (('4489', 67**2), ('357', 67**2/4/pi), ('3.5', 67**2/36**2), ('1.8e3', (2871/67)**2),
             ('5.6e3', ((67 + 963 + 3969)/67)**2)):
    row('nt-closed', 'Lambda from another first power', t, v)
dL = 0.73**2 - h2
row('nt-closed', 'for 73: more matter, %', '56', 100*dL/mn)
row('nt-closed', 'or a larger Lambda, %', '26', 100*dL/oL)
row('nt-closed', 'the angle then, errors', '70', (theta(sky(oL=1 + dL/oL)) - theta(s0))/ETH,
    note='from ours; from the measured angle %.1f'%((theta(sky(oL=1 + dL/oL)) - TH0)/ETH))
row('nt-closed', 'q_0', '-0.527', w.look['q0'])
row('nt-closed', 'the acceleration began at', '0.63', brentq(lambda z: mn*(1 + z)**3 - 2*oL, 0, 2))
row('nt-closed', 'the age (Gyr)', '13.81', w.look['age']*9.7779222)
row('L sec:gravity', 'the volume of space doubles in (Gyr)', '3.5', 9.7779222*quad(lambda v: 1/(3*v*sqrt(mn/v + oL)), 1, 2)[0])
Rr = 1.616255e-35*sqrt(0.905*67**2*exp(2*iA)*log(2)/pi)
row('kept-for-sure', 'quanta as long as our region is wide, from all its matter', '1e121',
    1.87834e-26*mn*4*pi/3*Rr**4*2.99792458e8/1.054571817e-34/pi, some=0.5)
row('nt-closed', 'the final rate', '55.7', 100*sqrt(oL))
Oq = mn/(mn + oL)
age0 = 2/3/sqrt(1 - Oq)*asinh(sqrt((1 - Oq)/Oq))*9.7779222/sqrt(mn + oL)
row('nt-closed', 'radiation in the age, %', '0.03', 100*(age0/(w.look['age']*9.7779222) - 1))
zeq = mt/(c.FIT_GAMMA*(1 + P.N_eff*7/8*(4/11)**(4/3))) - 1
row('nt-closed', 'z at which matter took over', '3399', zeq)
row('nt-closed', '1 + w over the drift of alpha', '91', 2*iA/3)
row('nt-closed', 'with the electron as the unit', '46', iA/3)
row('nt-closed', 'of the density in this unit', '1.4e-4', (8*a0**2 - 10*a0**5)/3)
row('nt-closed', 'fall of h_t in an e-fold at w = -0.9, %', '15', 100*1.5*0.1)
# what would raise H0
dS = w.END['dS']
goal = 0.735**2
TP = lambda s, **k: (theta(s, **k) - theta(s0))/ETH
x = (goal - h2)/oL
row('hubble-tension', 'Lambda changed alone to 73.5, the angle in errors', '76', TP(sky(oL=1 + x)),
    note='from ours; from the measured angle %.1f'%((theta(sky(oL=1 + x)) - TH0)/ETH))


def beginning(n=12, m=1.0):
    """the baryons and the relics, over ours, with n closings to a horizon and a relic m times as heavy"""
    mX = w.END['mX']*m
    dS = -2*float(c.lambertw(-sqrt(n*pi/4)*mX, -1).real)
    HH = 2*pi*mX/dS
    g_ = lambda h_: h_**3/(h_**1.5*exp(-0.75*sqrt(h_/c.MP_OVER_MA)))
    r = g_(HH)/g_(w.END['H'])
    return n/12*r, m*n/12*exp(w.END['dS'] - dS)*r


def single(f, lo, hi):
    """the angle where one dial, u, has brought H0 to 73.5; f gives the factor of H0^2, Lambda, relics, and
    baryons"""
    def hh(u):
        g, L, R_, B_ = f(u)
        return g*(oL*L + s0.oc*R_ + s0.b*B_ + s0.n(0.0)) - goal
    u = brentq(hh, lo, hi)
    g, L, R_, B_ = f(u)
    return u, abs(theta(sky(oL=L, oc=R_, ob=B_)) - theta(s0))/ETH


D4 = {'the bit, with masses and rates in its unit': (lambda u: (exp(-2*u), exp(4*u), exp(u), 1), -0.01, 0.5),
      'the scale, H0 in its unit': (lambda u: (1, exp(4*u), exp(u), 1), -0.01, 0.5),
      'the placements': (lambda u: (1, 1, beginning(12*u)[1], beginning(12*u)[0]), 0.8, 3),
      "the relic's mass": (lambda u: (1, 1, beginning(12, u)[1], beginning(12, u)[0]), 0.9, 1.6)}


def pair(nm, f, lo, hi):
    """Lambda with one other dial, H0 = 73.5 and our angle kept: DESI's chi-squared"""
    u = brentq(lambda u: theta(*f(u)[:1], **f(u)[1]) - theta(s0), lo, hi)
    s_, k_ = f(u)
    return '%s (%.3f) %.0f'%(nm, u, desi(s_, **k_))


def with_curv(u):
    return sky(oL=(goal - u - mn)/oL), dict(ok=u)


def with_early(u):
    return sky(oL=(goal - mn)/oL), dict(early=u)


def lad(s, **k):
    return desi(s, **k) + ((theta(s, early=k.get('early', 0.0),
                                  **{a: b for a, b in k.items() if a != 'early'}) - TH0)/ETH)**2 + ((Om(s,
            **{a: b for a, b in k.items() if a not in ('early', 'rd')}) - SN)/ESN)**2 + ((H0(s,
            **{a: b for a, b in k.items() if a not in ('early', 'rd')}) - 73.50)/0.81)**2


row('hubble-tension', 'the angle, DESI, the supernovae, and the ladder, ours', '103', lad(s0), unit=2)
f = minimize(lambda q: lad(sky(oL=1 + q[0]), late=q[1]*mt, early=q[2]), [0.22, 0.14, 0.11],
             method='Nelder-Mead', options=dict(xatol=1e-5, fatol=1e-3, maxiter=500))
for t, v, nn in zip(('22', '14', '11'), f.x, ('Lambda', 'matter after last scattering', 'recombination')):
    row('hubble-tension', 'three together, %s, %%'%nn, t, 100*v, unit=2)
row('hubble-tension', 'chi-squared then', '14', f.fun, unit=1.6)
g = goal/h2
row('hubble-tension', 'G rho larger by, %', '19', 100*(g - 1))
row('hubble-tension', 'the helium then', '0.015', 0.16*(sqrt(g) - 1),
    note="0.16 for a unit of the expansion's rate")
row('hubble-tension', 'the same, %', '6', 100*0.015/our('helium'))
row('hubble-tension', 'in errors', '12', 0.015/0.0013)
dl = lambda s, z: dm(s, z)
E0 = quad(lambda z: 1/sqrt((1 + z)**3), 0, 0.5)[0]
full = quad(lambda z: 1/sqrt(Oq*(1 + z)**3 + 1 - Oq), 0, 0.5)[0]
opn = lambda z: 1/sqrt(Oq*(1 + z)**3 + (1 - Oq)*(1 + z)**2)
k_ = sqrt(1 - Oq)
no = sinh(k_*quad(opn, 0, 0.5)[0])/k_
dmag = 5*log10(full/no)
row('hubble-tension', 'supernovae at z = 0.5 fainter by (mag)', '0.21', dmag,
    note='than in open space with the same matter; than in flat space with matter alone %.2f'%(5*log10(full/E0)))
row('hubble-tension', 'less light, %', '17', 100*(1 - 10**(-0.4*dmag)))
row('hubble-tension', 'the step near us (mag)', '0.19', 5*log10(73.5/H))
row('hubble-tension', 'more light, %', '19', 100*((73.5/H)**2 - 1))
v3 = (69.7, 2.7), (71.1, 2.4), (71.7, 7.5)
W3 = sum(1/e**2 for _, e in v3)
m3 = sum(m_/e**2 for m_, e in v3)/W3
row('hubble-tension', 'masers, lenses, and merging bodies together', '70.5', m3)
row('hubble-tension', 'the error', '1.7', W3**(-0.5))
row('hubble-tension', 'above ours, errors', '1.9', (m3 - H)*sqrt(W3))
row('hubble-tension', 'the same, % of the measured', '4.5', 100*(1 - H/70.5))
row('hubble-tension', 'below the ladders, sigma', '1.5', (73.5 - m3)/hypot(W3**(-0.5), 0.81), unit=0.2)
v4 = v3 + ((65.0, 2.0),)
W4 = sum(1/e**2 for _, e in v4)
m4 = sum(m_/e**2 for m_, e in v4)/W4
sc = sqrt(sum(((m_ - m4)/e)**2 for m_, e in v4)/3)
row('hubble-tension', 'with Refsdal', '68.0', m4, unit=0.3)
row('hubble-tension', 'its error, scaled', '1.6', W4**(-0.5)*max(1, sc), unit=0.2)
row('hubble-tension', 'above ours, errors', '0.4', (68.0 - H)/1.6)
row('hubble-tension', 'the same, %', '1.0', 100*(1 - H/68.0))
row('hubble-tension', 'at 5 sigma with 1.2', '5', (73.5 - H)/1.2, unit=0.5)
# link by link, and the clocks
tl = 9.7779222/sqrt(oL)
row('third-link', '1/h_t in billion years', '17.6', tl)
row('third-link', "the memory's share, %", '68', 100*w.look['OL'])
row('reading-thirdlink', '1/h_t in sides of a bit', '6e60', X)
prot = 1.67262192e-27
SUN = 1.98841e30
aG = 1/(4*Lx(2))/y**2
row('two-clocks', 'the cooling mass (suns)', '2e10', a0**5*sqrt(mpe)*aG**(-2)*prot/SUN, some=0.3)
row('two-clocks', "ln of the horizon's clock", '140', Lx(X))
row('two-clocks', 'ln of (M_a/m_p)^3', '131', 3*Lx(y))
zeqL = (oL/mt)**(1/3) - 1
lt = lambda z: quad(lambda l: 1/s0.E(l), Lx(1 + z), Lx(1e8), limit=300)[0]*9.7779222
te = lt(zeqL)
row('two-clocks', 'the equality after the beginning (Gyr)', '10.3', te)
row('two-clocks', 'in 1/h_t', '0.59', te/tl)
row('two-clocks', "halos' collapse in the horizon's clock", '0.3', 5/tl)
row('two-clocks', 'and', '0.5', 8/tl)
ng = 2*zeta3/pi**2*T**3
rho = pi**2/15*c.FIT_T**4/c.FIT_GAMMA
eps = mt*rho/(2*zeta3/pi**2*c.FIT_T**3)
row('two-clocks', 'the reign of matter began at T/epsilon', '0.219', 60*zeta3/pi**4/3.38)
row('two-clocks', 'the same (K)', '9270', 60*zeta3/pi**4/3.38*eps*ME/KEV, unit=20)
t_s = lambda: 4*Lx(2)/3*0.0071*0.75*1.75*a0**2*mpe**2
row('two-clocks', "the heaviest stars' life over y^3", '1.5', t_s())
ts = t_s()*y**3*tick/GYR*1e9
row('two-clocks', 'the same (years)', '2e6', ts, some=0.25)
row('two-clocks', 'in 1/h_t', '1.2e-4', ts/tl/1e9)
row('two-clocks', 'the star that lives until the equality, suns', '1.2', 0.63*aG**(-1.5)*prot/SUN,
    note='from 0.63 G^(-3/2) m_p^(-2)')
B = lambda N, n_, k=2: 2*pi*3/((22*(N - 1) + 1 + 2*n_*(N - 1)**2/N)/3)
K = B(3, 3)
row('two-clocks', 'the exponent', '1.067', K)
row('two-clocks', 'what stands beside it', '15.7', K*iA - 3*Lx(y))
row('two-clocks', "beside the horizon's", '2.9', Lx(X) - iA)
row('two-clocks', "by light", '75.0', 1.5*iA - 3*Lx(y))
row('two-clocks', "in the proton's clock", '0.64', 1 - K/3)
row('two-clocks', "the stars'", '0.71', K - K/3)
row('two-clocks', 'with no generation', '1.26', B(3, 0))
row('two-clocks', 'with eight', '0.85', B(3, 8))
row('two-clocks', 'five colors', '0.52', B(5, 3))
row('two-clocks', 'color at alpha', '1.8', 6*pi/(7 + 11/3))
row('two-clocks', 'color at 3 alpha', '0.76', 6*pi/(21 + 11/3))
u, l_ = Lx(te*1e9/3e6), Lx(1e13/te/1e9)
row('two-clocks', 'at one, the equality after the first stars, e-folds', '17', u + (K - 1)*iA)
row('two-clocks', "the lightest stars' lives, e-folds", '15', Lx(1e13/3e6))
lo, hi = K - l_/iA, K + u/iA
row('two-clocks', 'the number lies between', '1.02', lo)
row('two-clocks', 'and', '1.13', hi)
row('two-clocks', 'chance, one in', '14', Lx(4)/Lx(hi/lo))
row('two-clocks', 'the horizon gains within a factor of ten, %', '82', 100*(10/11 - 1/11))


def ev(z):
    """the event horizon's pairs over its final count, at redshift z"""
    I = quad(lambda l: exp(l)/s0.E(l), -40, Lx(1 + z), limit=400)[0]/(1 + z)
    return I*I*oL


fz = lambda r: (oL/mt/r)**(1/3) - 1
row('two-clocks', "the event horizon's at the equality, %", '83', 100*ev(fz(1)))
row('two-clocks', 'gains within the factor, %', '52', 100*abs(ev(fz(10.0)) - ev(fz(0.1))))
# the years in which stars like the Sun shine
sf = lambda z: (1 + z)**2.7/(1 + ((1 + z)/2.9)**5.6)
ls = np.linspace(-3, Lx(16), 1500)
tt = np.array([lt(exp(l) - 1) for l in ls])[::-1]
SF = np.array([sf(exp(l) - 1) for l in ls])[::-1]
rr = np.array([oL/mt*exp(-3*l) for l in ls])[::-1]
cu = np.concatenate([[0], np.cumsum((SF[1:] + SF[:-1])/2*np.diff(tt))])
al = np.array([np.interp(t, tt, cu) - np.interp(t - 10, tt, cu, left=0) for t in tt])
yr = np.concatenate([[0], np.cumsum((al[1:] + al[:-1])/2*np.diff(tt))])
fr = lambda a_, b_: (np.interp(Lx(b_), np.log(rr), yr) - np.interp(Lx(a_), np.log(rr), yr))/yr[-1]
now = oL/mt
row('two-clocks', 'years of stars within a factor of ten, %', '90', 100*fr(0.1, 10), unit=4,
    note="Madau and Dickinson's rate, carried on")
row('two-clocks', 'at least as alike as today, %', '50', 100*fr(1/now, now), unit=6)
row('two-clocks', 'over, %', '71', 100*fr(1e-5, now), unit=6)
# the large numbers
for at, nm, t, v in (('large-numbers', 'electric force over gravity', '1.2e36', 4*Lx(2)*a0*y*y),
                     ('large-numbers', 'nucleons in a white dwarf', '1.7e57',
                      0.25*3.098*(4*Lx(2))**1.5*(y*1.00728/1.0)**3),
                     ('large-numbers', 'the final horizon', '6.2e60', X),
                     ('large-numbers', 'M_a over Lambda', '1.2e122', 2*pi*X*X/3/Lx(2)),
                     ('large-numbers', 'y', '7.8e18', y)):
    row(at, nm, t, v)
mB = mpe*1.0
ocb = s0.ratio
k22 = 2*Lx(2)/(1 + ocb)*(1 - 0.005)
row('large-numbers', 'nucleons at T_*, over X y', '0.22', k22)
row('large-numbers', 'the same', '1.1e79', k22*X*y)
row('large-numbers', 'its form', '3.7', 0.25*3.098*(4*Lx(2))**1.5*1.00728**3)
aMa = 1/float(w.p.at_Ma[0])
row('large-numbers', 'ln X, beside', '2.94', Lx(X) - iA)
row('large-numbers', "color's exponent", '46.96', pi/7/aMa)
row('large-numbers', "the proton over color's scale", '2.26', Lx(938.272/98.0))
row('large-numbers', 'the power beside', '1.21', pi/7/aMa - Lx(938.272/98.0) - Lx(y), unit=0.02)
row('large-numbers', 'X/y^3', '1.3e4', X/y**3)
row('large-numbers', 'the mass that would make it one (MeV)', '40', Mg*1e3*X**(-1/3))
row('large-numbers', '7/3pi', '0.743', 7/3/pi)
row('large-numbers', 'alpha(0)/alpha(M_a)', '0.764', a0/aMa)
row('large-numbers', 'beside 53/42', '4.9', iA - 53/42/aMa, unit=0.2)
row('large-numbers', '3pi/7', '1.35', 3*pi/7)
DE = (c.G_LAMBDA/(8*pi)*(4*Lx(2))**2)**0.25*Mg*1e12
row('large-numbers', "the density's scale (meV)", '2.24', DE)
row('large-numbers', 'alpha larger by 1%: the final horizon nearer by', '3.9', exp(0.01/1.01*iA))
row('large-numbers', '3pi/7alpha(M_a)', '141', 3*pi/7/aMa)
row('large-numbers', 'the mass off by a factor', '23', (X/y**3)**(1/3))
row('large-numbers', '864^6', '4.2e17', 864.0**6)
Ta = TKEL*(2*oL/mn)**(1/3)
row('large-numbers', 'T_a (K)', '4.45', Ta)
rip = C.perturbations()
Hs = rip['Hstar']*c.MP_OVER_MA
ht = 1/X
N60 = Lx(Hs/(sqrt(3)*ht)*(Ta*KEV/ME)/w.END['T']/Ma*(3.93/105.17)**(1/3))
row('large-numbers', 'e-folds that can be seen', '60.0', N60)
row('large-numbers', 'before the pivot', '5.5', N60 - rip['N'])
aef = 1/c.ALPHA_EFF_MU if c.ALPHA_EFF_MU < 1 else c.ALPHA_EFF_MU
row('count-and-path', "the muon's shares", '0.16', 3/aef/2/pi*Lx(Ma/w.p.muon))
row('count-and-path', 'e-folds to one', '285', 2*pi*aef/3)
row('count-and-path', "the path by the sky's Lambda", '137.035', iA + 0.5*Lx(oL/0.3107),
    note='Planck 2018, 67.36 and 0.6847')
row('count-and-path', 'the error', '0.013', 0.5*0.0082/0.3107)
a2 = 1/48.9
row('count-and-path', 'the weak force grows strong after', '97', 2*pi/(19/6)/a2)
row('count-and-path', 'the condensate stops it after', '38', Lx(Ma/w.p.v))
row('count-and-path', 'the power of M_a/m_X', '2.14', 2*dS/(dS - 2))
for at, nm, t, v in (('count-and-path', 'v below M_a', '37.9', Lx(Ma/w.p.v)),
                     ('count-and-path', 'the relic', '13.5', 2*Lx(864)),
                     ('count-and-path', 'the electron', '51.0', Lx(Ma)),
                     ('count-and-path', "color's scale", '45.8', Lx(Mg*1e3/98.0)),
                     ('count-and-path', 'the proton', '43.5', Lx(y)),
                     ('count-and-path', 'the final rate', '140.0', Lx(X)),
                     ('count-and-path', 'dark energy', '70.3', Lx(Mg*1e12/DE)),
                     ('count-and-path', "the neutrinos' scale", '67.8', Lx(Ma/w.p.lam_nu)),
                     ('count-and-path', "color's path", '47.0', pi/7/aMa)):
    row(at, nm, t, v)
un = iA/4
row('count-and-path', 'a quarter of the path', '34.26', un)
nu_ = [Lx(Ma/m_)/un for m_ in w.p.nu['m']]
for t, v in (('4.09', Lx(X)/un), ('2.05', Lx(Mg*1e12/DE)/un), ('1.96', nu_[2]), ('2.09', nu_[0]),
             ('1.11', Lx(Ma/w.p.v)/un), ('1.37', pi/7/aMa/un)):
    row('count-and-path', 'steps below the bit scale', t, v)
# one ruler
f_ = (1 - a0**3)**2
ep = 4*a0**2 - 2*a0**5
row('one-ruler', 'the two lengths differ by', '1.07e-4', (1 - f_)/a0)
row('one-ruler', 'epsilon', '2.1e-4', ep)
row('one-ruler', "the density's scale (meV)", '2.2385', (6*Lx(2)/67**2*exp(-70 - ep))**0.25*ME*1e12)
KH = (1e5/3.0856776e22/299792458.0)**2*3
lam = lambda o: o*KH
row('one-ruler', 'Lambda (1e-52 m^-2)', '1.087', lam(oL)*1e52)
row('one-ruler', 'by the sky', '1.103', lam(0.3145)*1e52)
row('one-ruler', 'its error', '0.023', lam(0.0066)*1e52, unit=2e-3)
row('one-ruler', 'by the sky (meV)', '2.246', DE*(1.103/1.0873)**0.25)
row('one-ruler', 'with DESI', '2.267', DE*(1.145/1.0873)**0.25, unit=2e-3)
row('one-ruler', 'the errors', '0.012', DE*0.25*0.023/1.103)
row('one-ruler', 'and', '0.008', DE*0.25*0.015/1.145, unit=2e-3)
row('one-ruler', 'G Lambda (1e-122)', '2.840', c.G_LAMBDA*1e122)
row('one-ruler', 'by the sky', '2.88', c.G_LAMBDA*1e122*1.103/1.0873)
row('one-ruler', 'with DESI', '2.991', c.G_LAMBDA*1e122*1.145/1.0873, unit=2e-3)
aGe = exp(35 - f_*iA)/4/Lx(2)
row('one-ruler', 'G m_e^2 (1e-45)', '1.75182', w.p.alpha_G*1e45)
aGm = 1/C.PLANCK_MASS**2
row('one-ruler', 'the measured', '1.75181', aGm*1e45)
cnt = 35 + Lx(1/(4*Lx(2)*aGm))
row('one-ruler', 'passages in a turn by the measured G', '137.0359', cnt)
row('one-ruler', '1/alpha(0) by the measured G', '137.03601', cnt + 2*a0**2, note='1/f - 1 = 2 alpha^3')
row('one-ruler', 'the flight by the measured Lambda', '137.03', iA + 0.5*Lx(1.0873/1.103))
row('one-ruler', 'with DESI', '137.01', iA + 0.5*Lx(1.0873/1.145))
row('one-ruler', 'the 70 by the measured density', '69.99', 70 + Lx(1.0873/1.103))
row('one-ruler', 'with DESI', '69.95', 70 + Lx(1.0873/1.145))
row('one-ruler', "G's drift that clocks allow (1e-17 a year)", '3', 137*2.5e-19*1e17)
row('one-ruler', "the proton's light in its turn", '0.890', (35 + 2*Lx(y))/iA)
row('one-ruler', 'on its last flight', '0.973', 1 - Lx(2871/67)/iA)
row('one-ruler', "the pion's in its turn", '0.918', (35 + 2*Lx(Mg/0.13957))/iA)
row('reading-ruler', "today's horizon before the final one, e-folds", '0.2', Lx(h/sqrt(oL)))
row('dark-density', 'the length of the density (micrometres)', '88', inv*1e6/(DE*1e-12))
row('dark-density', 'Delta m^2_31 over Lambda', '5.93e62', w.p.nu['D31']*(ME*1e9)**2/(1.0875e-52*(inv*1e9)**2))
u_ = 2.5094e-3/(1e-52*(inv*1e9)**2)
row('dark-density', 'the measured', '5.84e62', u_/1.103)
row('dark-density', 'with DESI', '5.63e62', u_/1.145)
row('dark-density', "below DESI's, %", '5', 100*(1 - 1.0873/1.145), unit=1)
A = lambda s, **k: abs(theta(s, **k) - theta(s0))/ETH
f1 = fit1(lambda x: desi(sky(oL=1 + x)), -0.05, 0.2)
f2 = fit1(lambda x: desi(s0, w0=-1 + x), -0.1, 0.2)
f3 = fit1(lambda x: desi(s0, rd=1 + x), -0.03, 0.05)
f4 = fit1(lambda x: desi(s0, late=x*mt), -0.05, 0.1)
f5 = fit1(lambda x: desi(sky(nu=[x/3]*3)), 1e-8, 3e-6)
for nm, t, v, u in (('ours', '37', desi(s0), None), ('a larger Lambda, %', '6.7', 100*f1[0], None),
                    ('its error', '1.4', 100*f1[1], None), ('chi-squared', '13', f1[2], None),
                    ('w', '-0.94', -1 + f2[0], None), ('chi-squared', '15', f2[2], None),
                    ('a ruler of (Mpc)', '148.8', 147.0647*(1 + f3[0]), 0.2),
                    ('chi-squared', '16', f3[2], None), ('late matter, %', '3.3', 100*f4[0], None),
                    ('chi-squared', '20', f4[2], None), ('heavier neutrinos', '21', f5[2], None),
                    ('their sum (eV)', '0.55', f5[0]*ME*1e9, 0.1)):
    row('dark-density', 'DESI alone: ' + nm, t, v, unit=u)
an = [A(sky(oL=1 + f1[0])), A(s0, w0=-1 + f2[0]), A(s0, late=f4[0]*mt), A(sky(nu=[f5[0]/3]*3))]
row('dark-density', 'the least move of the angle', '19', min(an))
row('dark-density', 'the most', '60', max(an), unit=3)
row('dark-density', 'Lambda +5% and relics -2%', '15', desi(sky(oL=1.05, oc=0.98)))
row('dark-density', 'G Lambda 2.99(3) from ours', '5', (2.99 - 2.840)/0.03)
e_ = 4*a0**2 - 2*a0**5  # the small number of the lemma on one path with two lengths
Ts = (3*pi**2*Lx(2)/67**2/zeta3)**(1/3)*exp(-(70 + e_)/3)*(mt/mn/eps)**(1/3)
row('dark-density', 'which lowers T_* by', '7e-5', 1 - exp(-e_/3))
row('dark-density', 'T_* over m_e', '5.95e-10', Ts)
row('dark-density', 'T_* (K)', '3.53', Ts*ME/KEV)
row('dark-density', "epsilon, the relics' part (M_a)", '4.2e-28', s0.oc/mt*eps/Ma,
    note='epsilon less the baryons and the neutrinos')
row('dark-density', "the final horizon's clock over the stars'", '8.6e3', 67/3/sqrt(pi)*exp(35)*mpe**2/y)
# the size of the final horizon
Rb = sqrt(1/4/pi)/Mg
row('last-horizon', "one bit's horizon under the electron's wavelength", '5e22', 1/ME/Rb, some=0.12)
Nr = 4*pi*(1/ME*Mg)**2
row('last-horizon', 'bits by the least surface that carries its energy', '3e45', Nr, some=0.15)
row('last-horizon', "by the electron's whole wave", '1e47', 4*pi*(2*pi*Ma)**2, some=0.1)
row('last-horizon', 'by a horizon as hot as its mass', '7e43', 4*pi*(Ma/2/pi)**2, some=0.1)
row('last-horizon', 'bits that hold its charge', '0.4', 12*pi*a0/Lx(2))
row('last-horizon', 'bits at which closings are sure', '1.6e14', 4*pi/w.END['H']**2)
row('last-horizon', 'its energy lowers the count, a part in', '1e83', 1/(2*pi*X/Ma/Lx(2)/(4*pi*X*X)), some=9,
    note='order of magnitude')
mp.mp.dps = 160
ia = mp.mpf(31104)/(79 + 48*mp.sqrt(2) + 42*mp.sqrt(3) + 3*mp.sqrt(6))
N_ = 4489*mp.exp(2*ia)
lo_ = N_ - mp.floor(N_)
row('last-horizon', 'the photon would miss at the whole number below', '7e-126', float(lo_/ia/2/N_))
row('last-horizon', 'the chances at the one above, more than one by', '3e-127', float((1 - lo_)/ia/2/N_))
row('last-horizon', "the proton's path is shorter by", '3.76', Lx(2871/67))
row('last-horizon', 'its photon crosses with', '0.973', 1 - a0*Lx(2871/67))
row('last-horizon', "an electron's if the proton's were sure", '1.027', 1 + a0*Lx(2871/67))
row('last-horizon', 'the path around helium, one photon for all', '34', iA/4)
row('last-horizon', 'a universe one e-fold larger, errors', '30', (1 - exp(-2))/0.03, some=0.1)
close()
