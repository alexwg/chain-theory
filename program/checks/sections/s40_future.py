"""Sec. S40 Future: the end state, the last thing recorded, what cannot return, the plateau's quantum spread, the
vacuum's lifetime, how matter ends, and the drift of redshifts.
"""
from math import exp, log, pi, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

from ledger import close, row
from ours import C
from skies import c, w


P = c.P
Lx = log
s0 = w.sky
oL, mt = s0.oL, s0.b + s0.oc
mn = mt + s0.n(0.0)
h = w.look['h']
a0 = c.ALPHA
X = 67*exp(1/a0)/sqrt(4*pi)
Mg = w.p.Ma*C.GEV
inv = w.HBARC/100
GYR = 3.15576e16
SUN = 1.98841e30
hb, cl, G_, kB = 1.054571817e-34, 299792458.0, 6.6743e-11, 1.380649e-23
Hi = 100*sqrt(oL)*1e3/3.0856776e22
tl = 1/Hi/GYR
N = c.LOG2_NT
Nt = 2.0**(N - 400)*2.0**400
S = Nt*Lx(2)
row('end-state', 'the final rate', '55.7', 100*sqrt(oL))
row('end-state', '1/H (Gyr)', '17.6', tl)
row('end-state', 'its temperature (K)', '2.19e-30', hb*Hi/2/pi/kB)
row('end-state', 'its entropy', '3.32e122', S)
eta = lambda z: quad(lambda l: exp(l)/s0.E(l), -60, Lx(1 + z), limit=500)[0]
ev = eta(0.0)*9.7779222
row('end-state', 'the event horizon (Gly)', '16.7', ev)
ze = brentq(lambda z: quad(lambda l: exp(l)/s0.E(l), 0, Lx(1 + z))[0] - eta(0.0), 0.5, 5)
row('end-state', 'a source there is seen at', '1.87', ze)
row('end-state', 'light as cold as the end (years)', '1.2e12', Lx(2.7255/(hb*Hi/2/pi/kB))*tl*1e9, some=0.06)
row('end-state', 'the largest black hole that evaporates (suns)', '2.8e22', cl**3/(4*G_*Hi)/SUN)
bb = 5120*pi*G_**2*SUN**3/(hb*cl**4)/3.15576e7
row('end-state', "a black hole's life by photons (years)", '1.3e67', bb*(1/(15360*pi))/3.371e-5, some=0.03,
    note="Page's rate for photons, 3.371e-5")
fe = eta(0.0)**2*oL
row('last-told', "the event horizon's share today", '0.905', fe)
row('last-told', 'bits left', '4.5e121', (1 - fe)*Nt)


# at a later age: the scale factor from the time
def zat(t):
    return brentq(lambda l: quad(lambda x: 1/s0.E(x), l, Lx(1e8), limit=400)[0]*9.7779222 - t, -8, 2)


def ev_at(t):
    l = zat(t)
    return (quad(lambda x: exp(x)/s0.E(x), -60, l, limit=500)[0]*exp(-l))**2*oL


row('last-told', 'left at 32 billion years', '2e120', (1 - ev_at(32.0))*Nt)
# surprisal still to cross it: 2 pi times the sum of (lambda - lambda_0) T_kk over the horizon's rays, lambda
# the affine length
l = np.linspace(0, -14, 4001)
Ez = np.array([s0.E(x) for x in l])
aa = np.exp(-l)
ch = np.interp(-l, -l[::20], [quad(lambda x: exp(x)/s0.E(x), -60, y_, limit=300)[0] for y_ in l[::20]])
dl_ = np.abs(np.diff(l))
lam = np.concatenate([[0], np.cumsum((aa[1:]/Ez[1:] + aa[:-1]/Ez[:-1])/2*dl_)])
f_ = 4*pi*(ch*aa)**2*2*pi*lam*3*mn*np.exp(3*l)/(8*pi)/aa**2*aa/Ez
I_ = float(np.sum((f_[1:] + f_[:-1])/2*dl_))/(pi/oL)
row('last-told', 'surprisal still to cross, over what is left, % more', '1', 100*(I_/(1 - fe) - 1))
V4 = 1/(X*X)
# spreads of the growth: 1/sqrt(3 (4 pi/3)/h^3 h ...) cells in a horizon and a Hubble time
cells = lambda H_: 3*4*pi/3/H_**3
row('everpresent', "spread of the growth at the end of inflation", '4e-11', cells(w.END['H'])**(-0.5))
row('everpresent', 'at the final horizon', '2e-92', cells(1/X)**(-0.5))
t0 = w.look['age']*9.7779222*GYR
tp = hb/(Mg*1.602176634e-10)
lp = tp*sqrt(1/(4*Lx(2)))
row('everpresent', '1/sqrt(V) today, Planck units', '1.5e-122', (lp/t0)**2)
row('everpresent', 'Lambda', '2.8e-122', c.G_LAMBDA)
kg = 2*pi*cl*(cl/Hi)/hb
row('no-recurrence', 'nats that a kilogram takes', '3.0e69', kg)
row('matter-ends', 'pairs that a kilogram takes', '4.3e69', kg/Lx(2))
E_ = 2*hb*Hi/360/pi/1.602176634e-19
row('no-recurrence', "the patch's heat (eV)", '2e-36', E_)
row('no-recurrence', 'below a kilogram', '1e71', cl**2/1.602176634e-19/E_, some=3, note='order of magnitude')
# the plateau
rip = C.perturbations()
mu = c.Perturbations()
m_ = mu.H0*sqrt(mu.jend)/pi
row('condensation-ends', 'mu (M_P)', '0.0206', m_, note='reduced Planck masses')
N1 = mu.N1
ph = lambda N_: mu.s.sol(N1 - N_)
hub = lambda N_: exp(ph(N_)[2])
rat = lambda N_: hub(N_)/(2*pi*abs(ph(N_)[1]))
Ns = rip['N']
row('condensation-ends', 'spread over roll at the pivot', '4.6e-5', rat(Ns))
row('condensation-ends', 'the field there (M_P)', '0.65', ph(Ns)[0])
eps = lambda N_: 0.5*ph(N_)[1]**2
Ne = brentq(lambda N_: eps(N_) - 1, 1e-6, 1.0)
row('condensation-ends', 'where the expansion stops accelerating', '9.5e-8', rat(Ne))
row('condensation-ends', 'the field there', '0.033', ph(Ne)[0])
Hp = mu.H0
fe_ = lambda R_: (R_*4*pi*m_**2/Hp)**(1/3)
row('condensation-ends', 'eternal from (M_P)', '13.5', fe_(6**(-0.5)))
row('condensation-ends', 'one from', '18.2', fe_(1.0))
ef = lambda f_: f_**4/8/m_**2
row('condensation-ends', 'e-folds before the end', '9.9e6', ef(fe_(6**(-0.5))))
row('condensation-ends', 'and', '3.3e7', ef(fe_(1.0)))
row('condensation-ends', 'the same in bit scales', '4.5', fe_(6**(-0.5))*c.MP_OVER_MA)
gain = lambda f_: 8*pi**2/Hp**2*(2*m_**2/f_**3)**2  # dS/dN = S (V'/V)^2
far = fe_(6**(-0.5))
row('condensation-ends', 'nats that the horizon gains in an e-fold there', '12', gain(far))
back = 8*pi**2/Hp**2*m_**2*(1/sqrt(8*m_**2*2e5) - 1/far**2)
row('condensation-ends', 'nats from the start back to there', '1.4e9', back)
row('condensation-ends', 'half of it', '7e8', back/2)
row('condensation-ends', 'a fall over one e-fold at the pivot, standard deviations', '2e4', 1/rat(Ns))
# the vacuum
row('vacuum-late', 'exponent at 2e-4', '1.3e5', 8*pi**2/3/2e-4)
row('vacuum-late', 'exponent of Hawking and Moss, at most', '3.3e122', S)
row('vacuum-late', 'at 1.1e-3', '2.4e4', 8*pi**2/3/1.1e-3)


def cone():
    I = lambda l: quad(lambda x: exp(x)/s0.E(x), 0, l, limit=200)[0]**3*4*pi/3*exp(-3*l)/s0.E(l)
    return quad(I, 0, Lx(1e6), limit=300)[0]*h**4


row('vacuum-late', 'four-volume of our past light cone', '0.12', cone(), note='in 1/H0^4')
row('vacuum-late', "ln10 of a bubble's chance (below -10000)", '10000',
    2.4e4/Lx(10) - Lx(0.12*(Mg*1e0/(h*100*1e3/3.0856776e22*6.582119569e-25))**4)/Lx(10), some=0.1,
    note='-10^4: with the exponent at 1.1e-3')
iw = 127.95*0.2312
row('matter-ends', "the factor of the weak force at M_Z", '1e-161', 10**(-4*pi*iw/Lx(10)), some=9,
    note='log10 = %.1f'%(-4*pi*iw/Lx(10)))
row('matter-ends', 'the vertex', '1e54', (80.36/0.93827)**28, some=2)
mD, mn_, me = 1875.613, 939.565, 0.511
row('matter-ends', 'free from a deuteron (MeV)', '936', mD - mn_, unit=2, note='less the antileptons')
# the last body
Re = ev*9.4607e24
V_ = 4*pi/3*Re**3
nn = 336.0
ng = 410.73e6
et = s0.eta
row('matter-ends', 'neutrinos in the event horizon', '6e87', nn*1e6*V_)
row('matter-ends', 'baryons', '4e78', et*ng*V_)
rc = s0.oc*3*(1e5/3.0856776e22)**2/(8*pi*G_)
mX = w.END['mX']*Mg*1.78266192e-27
row('matter-ends', 'relics', '2e66', rc*V_/mX)
Mgrp = 5e12*SUN*kg/Lx(2)
f = lambda t: mn/oL*exp(3*zatb(t))
zatb = lambda t: -(t - 13.80953 - 0)/tl + corr
corr = zat(60.0) + (60.0 - 13.80953)/tl
row('matter-ends', 'the matter that thins holds back as many as the group (Gyr)', '144',
    brentq(lambda t: Lx(f(t)*Nt) - Lx(Mgrp), 60, 300), unit=4, note='by the Hubble horizon')
for t, v in ((13.80953, '68'), (20.0, '88'), (30.0, '98'), (50.0, '99.9')):
    l = zat(t)
    row('matter-ends', "the Hubble horizon's share at %.0f Gyr, %%"%t, v, 100*oL/s0.E(l)**2)
H0s = 100*h*1e3/3.0856776e22
for z, t in ((0.5, '+2.4'), (1, '+2.2'), (2, '-0.2'), (3, '-2.9'), (4, '-5.5'), (5, '-7.9')):
    row('future-tests', 'velocity drift at z = %g (cm/s a decade)'%z, t,
        cl*100*H0s*3.15576e8*(1 - s0.E(Lx(1 + z))/s0.E(0)/(1 + z)))
row('future-tests', 'the drift changes sign at', '1.91', brentq(lambda z: 1 + z - s0.E(Lx(1 + z))/s0.E(0), 1,
        3))
close()
