"""Sec. S38 Galaxies: the split with DESI and what one change gains, the next release, the Hubble constant's
table, the relic's coldness, what else could make relics, a_0, and the forest.
"""
from math import exp, hypot, log, pi, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq, minimize
from scipy.stats import maxwell

from ledger import close, row
from ours import C, compare, late, our, ours
from skies import c, desi, distances, dm, E2, ESN, ETH, fit1, LT, m, Om, sky, SN, T, TH0, theta, VI, w, ZS


P, D = c.P, C.DATA
h = w.look['h']
H = 100*h
Omm = w.look['Om']
s0 = w.sky
LSUN = 1.98841e30
# the split
for at, m0, e0, s, q, n in (('desi-split', 68.17, 0.28, '-3.1', None, 'H0, DESI with the sky'),
                            ('desi-split', 68.34, 0.26, '4.0', '1.5', 'H0 with the latest joint fit')):
    row(at, n, s, (H - m0)/e0 if s[0] in '+-' else (m0 - H)/e0)
    q and row(at, 'the same, %', q, 100*(1 - H/m0))
row('desi-split', 'Omega_m, the latest', '4.2', (Omm - 0.3011)/0.0034)
row('desi-split', 'the same, %', '4.7', 100*(Omm/0.3011 - 1))
oL1 = 0.6834**2*(1 - 0.3011) - 4.2e-5
row('desi-split', 'Lambda below that fit, errors', '4.0', (oL1 - s0.oL)/(oL1*0.0125),
    note='error 1.25%, from its H0 and Omega_m')
hr = h*w.look['rd']*2997.92458
row('desi-split', 'h r_d (Mpc)', '98.95', hr)
row('desi-split', 'Omega_m against DESI alone', '2.1', (Omm - 0.2975)/0.0086)
row('desi-split', 'h r_d', '3.5', (101.54 - hr)/0.73)
row('desi-split', 'the same, %', '2.6', 100*(1 - hr/101.54))


def two(a, b, r=-0.92):
    u, v = (a - 0.2975)/0.0086, (b - 101.54)/0.73
    return (u*u + v*v - 2*r*u*v)/(1 - r*r)


row('desi-split', 'chi-squared of the two', '22', two(Omm, hr))
row('desi-split', 'the same for Planck 2018', '18', two(0.3153, 0.6736*147.09))
d0 = desi(s0)
o = ours()
thirteen = [x for x in compare.lines(o.values, o.uncertainty()) if x.key.startswith('D_')]
row('desi-split', "DESI's thirteen, with our own uncertainties", '36.5', compare.total(thirteen, o.values)[0])
eighteen = thirteen + [x for x in compare.lines(o.values, o.uncertainty())
                       if x.key in ('omega_b', 'omega_c', 'theta_MC', 'A_s', 'n_s')]
row('lists-parts', "the microwave background's five and DESI's thirteen", '50', compare.total(eighteen, o.values)[0])
row('lists-parts', 'its p', '8e-5', compare.total(eighteen, o.values)[2])


# with the angle and the supernovae's curve
def x3(s, rd=1.0, early=0.0, **k):
    return desi(s, rd=rd, early=early, **k) + ((theta(s, early=early, **k) - TH0)/ETH)**2 + ((Om(s,
            **k) - SN)/ESN)**2


b = x3(s0)
h2 = h*h
mt = s0.b + s0.oc
row('desi-split', 'with the angle and the supernovae', '44', b)
row('desi-split', "DESI's of it", '37', d0)
fl = fit1(lambda x: x3(sky(oL=1 + x)), -0.02, 0.08)
fw = fit1(lambda x: x3(s0, w0=-1 + x), -0.05, 0.05)
fe = fit1(lambda x: x3(s0, early=x), -0.02, 0.02)
fn = fit1(lambda x: x3(sky(nu=[n*x for n in s0.nu])), 0.01, 10)
fk = fit1(lambda x: x3(s0, ok=x*h2), -0.01, 0.01)
for n, f, t in (('Lambda', fl, '15'), ('w', fw, '13'), ('the moment of last scattering', fe, '10'),
                ("the neutrinos' masses", fn, '9'), ('the curvature', fk, '7')):
    row('desi-split', n + ' gains', t, b - f[2])
fr = fit1(lambda x: x3(s0, rd=1 + x), -0.01, 0.04)
row('desi-split', 'a longer ruler for the galaxies alone, %', '1.2', 100*fr[0])
row('desi-split', 'gains', '20', b - fr[2])
r = minimize(lambda q: x3(sky(oL=1 + q[0]), ok=q[1]*h2), [0.05, 0.002], method='Nelder-Mead',
             options=dict(xatol=1e-6, fatol=1e-4))
row('desi-split', 'open space with a larger Lambda: Omega_k', '0.0024',
    r.x[1]*h2/E2(sky(oL=1 + r.x[0]), 0.0, ok=r.x[1]*h2))
row('desi-split', 'Lambda, %', '5.8', 100*r.x[0])
row('desi-split', 'gains', '31', b - r.fun)
opx = r.x
row('desi-split', "that Lambda in e-folds of the photon's path", '0.03', 0.5*log(1 + r.x[0]))
r = minimize(lambda q: x3(sky(oL=1 + q[0], oc=1 + q[1])), [0.05, -0.02], method='Nelder-Mead',
             options=dict(xatol=1e-6, fatol=1e-4))
row('desi-split', 'in flat space: fewer relics, %', '2', -100*r.x[1])
row('desi-split', 'and a larger Lambda, %', '6', 100*r.x[0])


# energy that comes late: at a_c, w = -1 or as matter
def late_gain(zc, kind):
    def E2l(z, x):
        return E2(s0, z) + (x*mt*(1 if kind == 'L' else (1 + z)**3) if z < zc else 0)
    def chi(x):
        I = lambda z: quad(lambda l: exp(l)/sqrt(E2l(exp(l) - 1, x)), LT, log(1 + min(z, zc)), epsrel=1e-7,
                           limit=200)[0] + (quad(lambda l: exp(l)/sqrt(E2l(exp(l) - 1, x)), log(1 + zc),
                                                 log(1 + z), epsrel=1e-7, limit=200)[0] if z > zc else 0)
        r = w.look['rd']
        o = []
        for i, z in enumerate(ZS):
            A, B = I(z)/r, 1/sqrt(E2l(z, x))/r
            o += [(z*A*A*B)**(1/3)] if i == 0 else [A, B]
        d = np.array(o) - m
        zs = c.pub.last_scattering(s0.b, s0.b + s0.oc + s0.n(0.0))[0]
        th = theta(s0)*dm(s0, zs)/I(zs)
        return float(d@VI@d) + ((th - TH0)/ETH)**2 + ((Omm - SN)/ESN)**2
    return b - fit1(chi, -0.01, 0.08)[2]


g = [(z, k, late_gain(z, k)) for z in (0.2, 0.4, 0.7, 1.0, 3.0, 30.0) for k in 'Lm']
row('desi-split', 'energy that comes late gains at most', '17', max(x for _, _, x in g))


# the next release: five years, three of them the present ones
def nxt(x0, nc):
    mean, var = 13*0.4 + nc, 2*13*0.16 + 4*0.4*nc
    return mean, sqrt(var)


a, e = nxt(d0, 0.36*d0/0.6)
row('desi-split', "DESI's next chi-squared if we are right", '27', a)
row('desi-split', 'its spread', '6', e)
r3 = distances(s0) - m
do = distances(s0) - distances(sky(oL=1 + opx[0]), ok=opx[1]*h2)
mu = 0.6*r3 + 0.4*do
a, e = nxt(d0, float(mu@VI@mu)/0.6)
row('desi-split', 'the same if space is open', '52', a)
row('desi-split', 'its spread', '9', e)
f = minimize(lambda q: desi(sky(oL=1 + q[1]), rd=1 + q[0]), [0.01, 0.05], method='Nelder-Mead',
             options=dict(xatol=1e-6, fatol=1e-4))
dx = (d0 - f.fun)*5/3
row('desi-split', 'LambdaCDM fitted to DESI alone from ours, sigma, next', '6.3', sqrt(dx),
    note='from %.1f now'%(d0 - f.fun))
# the density of matter
row('desi-split', 'omega_m', '0.1428', mt + s0.n(0.0))
row('desi-split', 'below it, errors', '5.2', (mt + s0.n(0.0) - 0.13999)/0.00055)
q = distances(s0)
row('desi-split', 'D_M/r_d at 2.33', '0.3', abs(q[11] - 39.32)/0.33)
row('desi-split', 'D_H/r_d', '0.4', abs(q[12] - 8.600)/0.066)
row('desi-split', 'the same, %', '0.2', 100*abs(q[11]/39.32 - 1))
row('desi-split', 'the same, %', '0.3', 100*abs(q[12]/8.600 - 1))
rip = C.perturbations()
lt = late(w.p, T, rip['A'], rip['n'])
S8 = lt['S8']
for m0, e0, t, q_ in ((0.814, 0.017, '+1.4', '+3'), (0.806, 0.025, '+1.3', '+4'),
                      (0.792, 0.0171, '+2.7', '+5.8')):
    row('desi-split', 'S_8 against %.3f'%m0, t, (S8 - m0)/e0)
    row('desi-split', 'the same, %', q_, 100*(S8/m0 - 1))
for i, (m0, e0, t, q_) in enumerate(((67.36, 0.54, '-0.1', '-0.1'), (67.60, 0.42, '-0.7', '-0.44'),
                                     (68.17, 0.28, '-3.1', '-1.3'), (68.34, 0.26, '-4.0', '-1.5'),
                                     (70.39, 1.94, '-1.6', '-4.4'), (67.80, 2.72, '-0.2', '-0.74'),
                                     (71.6, 3.3, '-1.3', '-6'), (71.1, 2.3, '-1.7', '-5.3'),
                                     (69.7, 2.7, '-0.9', '-3.4'), (71.7, 7.5, '-0.6', '-6.1'),
                                     (73.6, 3.6, '-1.7', '-8.6'), (74.9, 1.9, '-4.0', '-10'),
                                     (73.49, 0.93, '-6.7', '-8.4'), (73.50, 0.81, '-7.7', '-8.4'))):
    row('desi-split', 'H0 against %g'%m0, t, (H - m0)/e0)
    row('desi-split', 'the same, %', q_, 100*(H/m0 - 1))
# the relic's coldness, with hbar c in GeV m
mX = w.END['mX']*w.Ma
He = w.END['H']*w.Ma
Tr = w.END['T']*w.Ma
TX = He/2/pi
pX = sqrt(3*mX*TX)
inv = w.HBARC/100
row('relic-cold', 'm_X/T', '30.23', w.END['dS'])
row('relic-cold', 'momentum at birth (GeV)', '3.1e12', pX)
row('relic-cold', 'its speed', '0.30', pX/hypot(pX, mX))
row('relic-cold', 'thermal wavelength in horizon radii', '2.9', 2*pi/sqrt(2*pi*mX*TX)*He)
gst = 4*pi/3*(mX*TX/(2*pi))**1.5/He**3
row('relic-cold', 'states of motion in a horizon', '0.18', gst)
row('relic-cold', 'omega_c of a gas', '0.021', gst*s0.oc)
ae = (P.g_today/P.g_entropy)**(1/3)*w.T*C.GEV/Tr
row('relic-cold', 'scale factor at the end', '6.5e-29', ae)
row('relic-cold', 'the horizon there spans today, m', '1.5', inv/He/ae)
row('relic-cold', "the relic's speed today, km/s", '6e-24', pX*ae/mX*299792.458)
GS = (1e-9, 3.36, 3.93), (1e-4, 3.36, 3.93), (1e-3, 10.6, 10.6), (0.05, 11.0, 11.0), (0.12, 17.5, 17.5), (0.2,
        40.0, 40.0), (0.5, 62.0, 62.0), (2.0, 78.0, 78.0), (10.0, 86.0, 86.0), (50.0, 91.0, 91.0), (300.0,
        105.17, 105.17), (1e20, 105.17, 105.17)


def stream(p0):
    """comoving metres streamed since the end with the momentum p0 there: radiation with the plasma's states,
    then matter"""
    gr = lambda T_, i: float(np.interp(log(T_), [log(x[0]) for x in GS], [x[i] for x in GS]))
    la0, la1 = log(ae), log(1e-2)
    def f(la):
        a = exp(la)
        T_ = w.T*C.GEV/a
        T_ = T_*(3.93/gr(T_, 2))**(1/3)
        Hh = sqrt(gr(T_, 1)*pi**2/90*T_**4/MPl_**2 + mt*(1e5/3.0856776e22*6.582119569e-25)**2/a**3)
        q_ = p0*ae/a
        return q_/hypot(q_, mX)/(a*Hh)
    x = np.linspace(la0, la1, 6001)
    y = np.array([f(z) for z in x])
    return float(np.trapezoid(y, x))*inv


MPl_ = 1.220890e19/sqrt(8*pi)
row('relic-cold', 'streamed, m', '24', stream(pX), some=0.06, note="with a rough table of the plasma's states")
row('relic-cold', 'for the momentum H_e, m', '16', stream(He), some=0.06)
row('relic-cold', 'for ten times its mass, km', '0.7', stream(10*mX)/1e3, some=0.08)
row('relic-cold', 'made in the plasma, km', '25', stream(3*Tr)/1e3, some=0.08)
for q, t in ((0.5, '21'), (0.99, '47')):
    row('relic-cold', 'thermal momenta, a share of %g below, m'%q, t, stream(maxwell.ppf(q)*sqrt(mX*TX)), some=0.06)
row('relic-cold', 'streams from relic to relic with so many masses', '290',
    brentq(lambda x: stream(x*mX) - 19.8e3, 10, 1000), some=0.05)
G_ = 6.6743e-11
rc = s0.oc*3*(1e5/3.0856776e22)**2/(8*pi*G_)
mkg = mX*1.78266192e-27
row('relic-cold', "the relic's mass (pg)", '17.5', mkg*1e15)
row('relic-cold', 'in suns', '9e-45', mkg/LSUN)
row('relic-cold', 'mass within 24 m, in relics', '1e-8', 4*pi/3*24**3*rc/mkg, some=1)
row('relic-cold', 'shorter than 0.14 Mpc by', '1e20', 0.14*3.0857e22/24, some=1)
Pn = mkg/rc/3.0856776e22**3
row('relic-cold', 'Poisson noise (Mpc^3)', '2.7e-55', Pn)
Pz = 2*pi**2/0.05**3*2.134e-9
row('relic-cold', "over the curvature's power at the pivot", '8e-52', Pn/Pz)
row('relic-cold', 'relics in a region of 230 km', '7e3', 4*pi/3*230e3**3*rc/mkg, some=0.1,
    note='a ball of this radius')
kn = 3.0856776e22/230e3
dc = 6.4*log(0.17*kn/0.0104)*(our('A_s')*1e-9*(kn/0.05)**(our('n_s') - 1 - 2.5e-4*log(kn/0.05)))**0.5
row('relic-cold', "the length at which the noise equals the power of inflation's perturbations at equality, km",
    '230', 230*(dc**2/(kn**3*Pn/2/pi**2))**(-1/3), some=0.12, note='by the logarithmic growth, 6.4 ln(0.17 k/k_eq)')
row('relic-cold', 'half-mode mass of 0.14 Mpc, suns', '6e7',
    4*pi/3*(0.14*3.0857e22/2)**3*mt*3*(1e5/3.0856776e22)**2/(8*pi*G_)/LSUN, some=0.2,
    note='a ball of this diameter')
# a relic on a quantized metric, and other sources
GN = 1/(4*log(2))/w.Ma**2
row('relic-not-made', 'lifetime against two gravitons (s)', '1e-13', w.HBAR/(1.4*GN**2*mX**5), some=0.6)
nm = 24*exp(-w.END['dS'])*3/(4*pi)
row('relic-not-made', 'T_reh (GeV)', '1.21e15', Tr)
row('relic-not-made', 'T_reh over m_X', '123', Tr/mX)
row('relic-not-made', "the kink's relics over the measured", '3e8', He/(512*pi*mX)/nm, some=0.1)
sz = 1.16638e-5**2*0.93827**2/(2*pi)*((77.3 - (1 - 4*0.2387)*54)/131.3)**2*3.8938e-28
row('relic-not-made', 'Z exchange on a nucleon in xenon (cm^2)', '2e-39', sz, some=0.4,
    note='a vector coupling, Y = 1/2: G_F^2 mu^2/2pi times (N - .045 Z)^2/A^2')
be = 1.20e-2
MP = 1.220890e19
pre = (pi**2*105.17/90)**0.5
MPr = MP/sqrt(8*pi)
for nme, MM in (("Planck's mass", MP), ('the reduced one', MPr)):
    nT = be*(Tr/MM)**3/(3*pre)
    O = nT*(3.93/105.17)*(2.7255*8.617333e-14)**3*mX/(1.0537e-5*w.HBARC**3)
nT = be*(Tr/MPr)**3/(3*pre)
O = nT*(3.93/105.17)*(2.7255*8.617333e-14)**3*mX/(1.0537e-5*w.HBARC**3)
row('relic-not-made', 'Omega h^2 with gravitons', '8e6', O)
# a_0
L_ = 1.087e-52
Lc = sqrt(3/L_)
M11 = 1e11*LSUN
hb, cl = 1.054571817e-34, 299792458.0
row('rotation-curves', 'nats taken by a galaxy', '5.9e110', 2*pi*M11*cl*Lc/hb)
a0 = 1.2e-10
rg = sqrt(G_*M11/a0)
row('rotation-curves', "Verlinde's share of the area's bits", '2e-6', rg/Lc, some=0.5,
    note='(r/L) at the radius where a galaxy pulls with a_0; twice it for S = (r/L)A/4G over A ln2')
lp2 = 2.612e-70
Nt = 4*pi*Lc**2/(4*lp2)
row('rotation-curves', 'radiation of the static patch over N_t ln 2', '1e-124', 0.03/Nt, some=0.2)
row('rotation-curves', "Lambda's pull there, in a_0", '9e-6', L_*cl**2/3*rg/a0, some=0.05)
aL = cl**2*sqrt(L_/3)
H0s = H*1e3/3.0856776e22
row('rotation-curves', 'a_Lambda/2pi', '8.6e-11', aL/2/pi)
row('rotation-curves', 'c H0/2pi', '1.04e-10', cl*H0s/2/pi)
row('rotation-curves', 'c H0/6', '1.09e-10', cl*H0s/6)
row('rotation-curves', 'H0 over c sqrt(Lambda/3)', '1.21', cl*H0s/aL)
# the forest
H3 = H*sqrt(E2(s0, 3.0)/h2)
kp = 0.009*H3/4
row('forest-pivot', "the forest's pivot (1/Mpc)", '0.69', kp)


def EH(k, ob, oc, h, ns, run=0.0):
    om = ob + oc
    O = om/h**2
    th = 1.00944
    s = 44.5*log(9.83/om)/sqrt(1 + 10*ob**0.75)
    al = 1 - 0.328*log(431*om)*ob/om + 0.38*log(22.3*om)*(ob/om)**2
    g = O*h*(al + (1 - al)/(1 + (0.43*k*s)**4))
    q = k/h*th**2/g
    L = log(2*e_ + 1.8*q)
    t = L/(L + (14.2 + 731/(1 + 62.5*q))*q*q)
    return (k/0.05)**(ns - 1 + run/2*log(k/0.05))*t*t*k


e_ = exp(1)
ln = rip['n']
RUN = -5.0e-4
Hp = lambda ob, oc, hh: 100*hh*sqrt((ob + oc)/hh**2*64 + 1 - (ob + oc)/hh**2)


def power(ob, oc, hh, A, n, run=0.0):
    k = 0.009*Hp(ob, oc, hh)/4
    f = lambda x: log(EH(x, ob, oc, hh, n, run))
    return A/(ob + oc)**2*exp(f(k))*k**3, (f(k*1.01) - f(k/1.01))/2/log(1.01)


a, b_ = power(s0.ob, s0.oc, h, 1e9*rip['A'], ln, RUN), power(0.022383, 0.12011, 0.6732, 2.1005, 0.96605)
row('forest-pivot', "our power over Planck's, %", '2.2', 100*(a[0]/b_[0] - 1))
row('forest-pivot', 'our slope, shallower by', '0.004', a[1] - b_[1])
tl = ln + RUN*log(kp/0.05) - 0.96605
row('forest-pivot', 'bluer tilt there', '0.005', tl)
row('forest-pivot', 'Delta^2', '0.36', 0.3495*a[0]/b_[0])
row('forest-pivot', 'the slope', '-2.301', -2.3052 + a[1] - b_[1], unit=2e-3)
Dl, nl = ours().values['forest_power'], ours().values['forest_slope']
for m0, e0, x, t in ((0.379, 0.032, Dl, '-0.7'), (-2.309, 0.019, nl, '+0.4'), (0.382, 0.026, Dl, '-1.0'),
                     (-2.313, 0.006, nl, '+2.0'), (0.260, 0.024, Dl, '+4.0'), (-2.340, 0.006, nl, '6.5')):
    row('forest-pivot', 'the forest against %g'%m0, t, (x - m0)/e0)


def two_(x, y, m1, e1, m2, e2, r):
    u, v = (x - m1)/e1, (y - m2)/e2
    return (u*u + v*v - 2*r*u*v)/(1 - r*r)


xo, xp = two_(Dl, nl, 0.310, 0.020, -2.340, 0.006, 0.51), two_(0.3495, -2.3052, 0.310, 0.020, -2.340, 0.006,
        0.51)
row('forest-pivot', "eBOSS's compression, ours", '44', xo)
row('forest-pivot', "more than Planck's best fit by", '9', xo - xp)
row('forest-pivot', 'the means with a correlation of 0.5, ours', '9',
    two_(Dl, nl, 0.382, 0.026, -2.313, 0.006, 0.5))
row('forest-pivot', "Planck's best fit", '6', two_(0.3495, -2.3052, 0.382, 0.026, -2.313, 0.006, 0.5))
row('forest-pivot', 'ours with none', '5', two_(Dl, nl, 0.382, 0.026, -2.313, 0.006, 0))
row('forest-pivot', 'the same in %', '-6.5', 100*(Dl/0.382 - 1))
row('forest-pivot', 'the slope, %', '+0.5', 100*(1 - nl/-2.313))
row('forest-pivot', 'against 0.260, %', '+37', 100*(Dl/0.260 - 1))
pr = lambda k: 1e9*rip['A']*(k/0.05)**(ln - 1 + RUN/2*log(k/0.05))/(2.1005*(k/0.05)**(0.96605 - 1))
row('forest-pivot', 'the neutrinos lower the small scales by, %', '3.6', 800*s0.n(0.0)/(mt + s0.n(0.0)),
    note='8 f_nu')
close()
