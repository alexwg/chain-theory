"""Sec. S37 Microwave background: what the acoustic angle fixes, where its difference comes from, what would remove
it, G by the sky, and the chi-squared of the five.
"""
import copy
from math import exp, hypot, log, pi, sqrt

import numpy as np
from scipy.optimize import brentq
from scipy.stats import chi2 as distribution

from ledger import bound, close, row, same
from ours import C, late
from skies import c, desi, ETH, fit1, sky, T, TH0, theta, w


P, D = c.P, C.DATA
t0 = theta(w.sky)
G = 1e-4


def slope(f):
    return (f(G) - f(-G))/(2*G)


s_oc, s_oL, s_ob = slope(lambda x: theta(sky(oc=1 + x))), slope(lambda x: theta(sky(oL=1
        + x))), slope(lambda x: theta(sky(ob=1 + x)))
doc = ETH/s_oc
row('joint-test', 'omega_c by the angle, +-', '0.0002', doc*w.sky.oc)


def rel(x):
    n = 12
    mX = w.END['mX']*(1 + x)
    dS = -2*float(c.lambertw(-sqrt(n*pi/4)*mX, -1).real)
    H = 2*pi*mX/dS
    T4 = H**2
    s = T4**0.75
    return exp(-dS)*mX*H**3/s


k = slope(lambda x: log(rel(x)))
row('joint-test', "the relic's mass by the angle, %", '0.03', 100*doc/k, note='omega_c goes as m_X^%.2f'%k)
row('joint-test', 'the angle in errors', '-2.8', (t0 - TH0)/ETH)
row('joint-test', 'the same, %', '-0.063', 100*(t0/TH0 - 1))
row('joint-test', 'r_d (Mpc)', '147.03', w.look['rd']*2997.92458)
rip = C.perturbations()
later = late(w.p, T, rip['A'], rip['n'])
row('joint-test', 'S_8', '0.838', later['S8'])
# the formula at the densities of Planck 2018's best fit, and H0 from the joint fit's angle and densities
q = c.pub.CMB_POINT
s = c.Sky.__new__(c.Sky)
s.N_eff = q['N_eff']
s.ob, s.oc, s.nu, s.oL = q['ob'], q['oc'], [0, 0, q['nu']], 0.0
s.setup()
s.oL = q['h']**2 - s.b - s.oc - c.FIT_GAMMA - s.n(0.0)
row('joint-test', "100 theta_MC at Planck 2018's best fit", '1.04089', 100*s.look(c.FIT_T)['theta'])


def free(ob, oc, th, nu):
    s = c.Sky.__new__(c.Sky)
    s.ob, s.oc, s.nu, s.oL = ob, oc, nu, 0.0
    s.setup()
    def f(h):
        s.oL = h*h - s.b - s.oc - c.FIT_GAMMA - s.n(0.0)
        return theta(s) - th
    h = brentq(f, 0.5, 0.9, xtol=1e-9)
    f(h)
    return h, s


one = [0, 0, q['nu']]
h, _ = free(0.022485/1.0018, 0.1193, 1.04075, one)
row('joint-test', "H0 from the joint fit's angle and densities", '67.59', 100*h)
row('joint-test', "the hydrogen atoms' omega_b", '0.022485', D['ob'][2])
row('joint-test', "the angle's own value less 0.00009", '1.04066', 1.04075 - 0.00009)
# our own errors of the angle
f = P.f_BL
row('joint-test', 'error of the angle from f_BL', '0.00015', abs(s_ob)*0.0026/0.8756)
row('joint-test', 'from the sphalerons', '0.00007', abs(s_ob)*0.0005/0.3328, unit=3e-5)
dT = 0.0006/2.7255
tT = lambda x: 100*w.sky.look(T*(1 + x))['theta']
row('joint-test', "from today's temperature", '0.00007', abs(slope(tT))*dT)
# where the 2.4 errors come from: from the joint fit's densities and the Lambda of its angle, step by step to
# ours
h, a = free(D['ob'][2], D['oc'][2], TH0, one)
st = [theta(a)]
oL0 = a.oL
b = c.Sky.__new__(c.Sky)
b.ob, b.oc, b.nu, b.oL = a.ob, a.oc, one, a.oL
b.setup()
b.oL = w.sky.oL
st.append(theta(b))
b.oc = w.sky.oc
b.setup()
st.append(theta(b))
b.ob = w.sky.ob
b.setup()
st.append(theta(b))
b.nu = list(w.sky.nu)
b.setup()
st.append(theta(b))
d = [(y - x)/ETH for x, y in zip(st, st[1:])]
row('joint-test', 'Lambda takes away', '3.9', -d[0])
row('joint-test', 'omega_c adds', '2.0', d[1])
row('joint-test', 'three neutrinos for one take', '0.5', -d[3])
z = lambda f, lo, hi: 100*brentq(lambda x: f(x) - TH0, lo, hi)
L = z(lambda x: theta(sky(oL=1 + x)), 0, 0.05)
row('joint-test', 'to remove it alone: Lambda larger by, %', '0.96', L)
row('relic-not-made', "the angle lower by the relics' states of negative energy, in errors", '0.25',
    (theta(sky()) - theta(sky(oc=1 - 4e-4)))/ETH, within=0.6)
row('joint-test', 'omega_c larger by, %', '0.44', z(lambda x: theta(sky(oc=1 + x)), 0, 0.05))
row('joint-test', 'omega_b smaller by, %', '1.3', -z(lambda x: theta(sky(ob=1 + x)), -0.05, 0))
x = z(tT, -0.01, 0.01)
row('joint-test', 'the temperature higher by, %', '0.20', x)
row('joint-test', "DESI's chi-squared, ours", '37', desi(w.sky))
row('joint-test', 'with Lambda larger by so much', '30', desi(sky(oL=1 + L/100)))
asked = fit1(lambda x: desi(sky(oL=1 + x)), -0.05, 0.2)[0]
row('joint-test', 'the Lambda that DESI asks for, %', '6.7', 100*asked)
row('joint-test', 'the angle there, in errors', '16', (theta(sky(oL=1 + asked)) - TH0)/ETH)
# G by the sky: the bit scale moved, the five by their measured errors
P5 = 'ob oc theta As_ ns'.split()
R = np.eye(5)
for i, j, r in C.CORR:
    if i in P5 and j in P5:
        R[P5.index(i), P5.index(j)] = R[P5.index(j), P5.index(i)] = r


def five(change=None):
    e = {k: (change or {}).get(k, D[k][2:4])[:2] for k in P5}
    return np.array([e[k][0] for k in P5]), np.array([e[k][1] for k in P5])


def ma(x):
    """our five with the bit scale moved by the share x, the units of atoms fixed"""
    s = copy.copy(w.sky)
    s.oL = w.sky.oL*(1 + x)**4
    s.oc = w.sky.oc*(1 + x)
    s.setup()
    return np.array([s.ob, s.oc, theta(s), w.own['As_'], w.own['ns']])


P18 = dict(C.SCENARIOS['Planck 2018 alone'])
r_f, r_s = 0.0026/0.8756, 0.0005/0.3328
own_ = [np.array([w.sky.ob*r, 0, s_ob*r, 0, 0]) for r in (r_f, r_s)] + [np.array([0, 0, slope(tT)*dT, 0, 0]),
        np.array([0, 0, 0, 0.004, 0])]
U = sum(np.outer(x, x) for x in own_)
for nm, ch in (('the joint fit', None), ('Planck 2018 alone', P18)):
    m5, e5 = five(ch)
    I = np.linalg.inv(R*np.outer(e5, e5))
    g = lambda x: float((ma(x) - m5)@I@(ma(x) - m5))
    x, e, v = fit1(g, -0.004, 0.008)
for nm, th0, e0, a_, b_ in (('the joint fit', TH0, ETH, '0.9969', '14'),
                            ('Planck 2018 alone', P18['theta'][0], P18['theta'][1], '0.9961', '17')):
    x = brentq(lambda x: theta(sky(oL=(1 + x)**(-2), oc=(1 + x)**(-0.5))) - th0, -0.03, 0.03)
    e = hypot(e0, sqrt(sum(o_[2]**2 for o_ in own_)))/abs(slope(lambda x: theta(sky(oL=(1 + x)**(-2),
            oc=(1 + x)**(-0.5)))))
    row('joint-test', "G over the laboratory's by the angle alone, " + nm, a_, 1 + x)
    row('joint-test', 'its error, with ours', b_, 1e4*e, note='in the last digits')
sG = slope(lambda x: theta(sky(oL=(1 + x)**(-2), oc=(1 + x)**(-0.5))))
row('joint-test', "the angle's own error in G, %", '0.11', 100*abs(ETH/sG))
row('joint-test', "f_BL's share of it, %", '0.07', 100*abs(s_ob*0.0026/0.8756/sG))
row('joint-test', "the sphalerons' share moves omega_b by", '0.2', w.sky.ob*0.0005/0.3328/0.00015,
    note="of Planck 2018's errors, 0.00015 and 0.00031")
row('joint-test', 'and the angle by', '0.25', abs(s_ob)*0.0005/0.3328/0.00031, unit=0.05)
o5 = np.array([w.own[k] for k in P5])
m5, e5 = five()
X = lambda m5, e5, R=R: float((o5 - m5)@np.linalg.inv(R*np.outer(e5, e5))@(o5 - m5))
x5 = X(m5, e5)
row('joint-test', 'chi-squared of the five', '13.4', x5)
row('joint-test', 'its p', '0.02', distribution.sf(x5, 5))
# the time in which the motion turns to heat, half of it in motion on the mean
least = sqrt(w.END['H']/c.MP_OVER_MA)


def after(t):
    """the angle in errors and the chi-squared of the five if it takes t e-folds"""
    f = exp(0.75*(t - least))
    th_ = theta(sky(ob=f, oc=f))
    d_ = o5*np.array([f, f, th_/o5[2], 1, 1]) - m5
    return (th_ - TH0)/ETH, float(d_@np.linalg.inv(R*np.outer(e5, e5))@d_)


for t, a_, x_ in ((0.0, '-3.0', '15'), (pi/2/90, '+2.5', '37')):
    row('condensation-end', 'the angle, %.3f e-folds to the heat'%t, a_, after(t)[0], within=0.6)
    row('condensation-end', 'the chi-squared of the five', x_, after(t)[1])
row('condensation-end', 'the least of it', '10', min(after(t)[1] for t in np.linspace(0, 0.012, 25)))
r_ = m5[1]/m5[0]/(o5[1]/o5[0])
row('closed-read-rules', 'share of relics by the ratio of the densities, over ours', '0.998', r_)
row('closed-read-rules', 'its error', '0.011',
    r_*sqrt((e5[0]/m5[0])**2 + (e5[1]/m5[1])**2 - 2*R[0, 1]*e5[0]*e5[1]/m5[0]/m5[1]))
row('joint-test', 'the angle by itself', '7.6', ((t0 - TH0)/ETH)**2)
four = [i for i in range(5) if i != P5.index('theta')]
d4 = ((o5 - m5)/e5)[four]
x4 = float(d4@np.linalg.solve(R[np.ix_(four, four)], d4))
row('joint-test', 'the other four without it', '2.7', x4)
row('joint-test', 'their p', '0.61', distribution.sf(x4, 4))
CONSTANT = 'ainv als thbar G mu tau ms ud s_ud cs bs Mt Vus Vcb Vub phi3 D21 D31 s12 s13 s23 delta'.split() + P5
chi = [C.chi2_of(w.own, C.LATEST, C.LATEST_CORR, [k for k in C.PUBLISHED if k not in CONSTANT or k in out])
       for out in ((), ('theta',))]
row('lists-parts', 'the constants without the angle', '23.4', chi[1]['chi2'])
same('lists-parts', 'their number', 26, chi[1]['n'])
row('lists-parts', 'their p', '0.61', distribution.sf(chi[1]['chi2'], chi[1]['n']))
# tau beside A_s, from A_s e^(-2 tau), whose errors and the correlation 0.92 give its own error, 0.005 to 0.006
dA = (o5 - m5)[3]/e5[3]
adds = [(0.5*log(o5[3]/m5[3])/s_ - 0.92*dA)**2/(1 - 0.92**2) for s_ in (0.0050, 0.0055, 0.0060)]
bound('joint-test', 'tau would add', '0.2', max(adds))
x18 = X(*five(P18))
row('joint-test', 'by Planck 2018 alone', '18.4', x18)
row('joint-test', 'its p', '0.002', distribution.sf(x18, 5))
xl = X(*five(dict(C.SCENARIOS["microwave fit without SPT's lensing"])))
row('joint-test', 'lower with the other set of the joint fit by', '0.6', x5 - xl)
th = 1.04100 - 0.00018 - 0.00009
row('joint-test', 'the later combination, in errors', '-3.5', (t0 - th)/0.00021)
row('joint-test', 'left with an unknown error of 0.21 in each band, sigma', '1.4', 0.215/(0.21/sqrt(2)),
    note='by its own estimate; 0.200/0.148 = 1.35', unit=0.1)
row('joint-test', 'an error that distinguishes zero from 0.200 at 5 sigma', '0.04', 0.200/5)
row('joint-test', 'N_eff in errors', '+1.9', (3.044 - 2.82)/0.12)
row('joint-test', 'the same, %', '+7.9', 100*(3.044/2.82 - 1))
close()
