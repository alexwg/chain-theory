"""Sec. S17, mass: the counts and other counts, the price of a way, and where each cloud ends."""
from math import acos, degrees, exp, log, log2, pi, sin, sqrt

from scipy.integrate import quad

from top_runs import Q
from quark_matrices import out
from ledger import close, row
from ours import AL, base, chain, GEV, MA, MEV, our, OWN


p = base()
r0 = (963/67)**2
mu = chain.MUON
ta = p.m_tau
me = MEV
sm = 4.6e-6
a = AL
ae = chain.ALPHA_EFF_MU
sq = lambda x, y=67: (x/y)**2
vG = p.v*GEV
COUNT = chain.V_COUNT*GEV
S = 46640
row('measuring-read', "the muon's network, the label not among the ways", '819', (107 - 16)*9)
row('measuring-read', "the tau's", '3321', (147 - 24)*27)
row('measuring-read', 'm_mu/m_e', '149', sq(819))
row('measuring-read', 'S1, electron', '67', 79 - 12)
row('measuring-read', 'muon', '963', (117 - 10)*9)
row('measuring-read', 'tau', '3969', (155 - 8)*27)
row('measuring-read', 'a label by whichever leg', '22.95', sq(107*3))
row('measuring-read', 'two letters', '2.55', sq(107))
row('count-unit', "the electron's pairs", '4489', 67**2)
row('count-unit', "the down quark's", '7225', 85**2)
row('webs-on-core', 'ways to fill or leave', '64', 4**3)
row('webs-on-core', 'all three filled', '27', 3**3)
row('link-entropy', 'the entropy of the mixture', '47', sq(107*exp(2*0.728)))
row('link-entropy', '(2,4) measured at the qubit', '0.35', 0.5*log(2))
row('link-entropy', '(3,3)', '0.37', log(3)/3)
row('link-entropy', 'all open, electron', '237', 79*3)
row('link-entropy', 'muon', '1053', 117*9)
row('link-entropy', 'tau', '4185', 155*27)
row('link-entropy', 'm_mu/m_e', '19.7', (1053/237)**2)
row('turn-ways', 'at the end of a turn only', '14.4', 963/67)
row('turn-ways', 'a proton behind light, 1e-19', '1', 0.938272/MA*1e19, within=0.6)
row('turn-ways', "bits open on the electron's network", '6.066', log2(67))
row('turn-ways', "what the states between leave out, tau, 1e-9", '1', 2*sqrt(1.777/MA)*1e9)
L = lambda hubs, f: 3*f(3, 3) + hubs*(f(3, 4) + 3*f(4, 2) + f(2, 2))
ways = lambda x, y: x*y
el = lambda f: L(1, f)
mu_ = lambda f: L(2, f)*9
row('turn-ways', 'each link alike', '6.012', 3 + (3*log2(9) + log2(12) + 3*3 + 2)/8)
row('turn-ways', 'by 1/d_a', '225.0', (mu_(lambda x, y: max(x, y))/el(lambda x, y: max(x, y)))**2)
row('turn-ways', 'by 1/d_a d_b', '213.9', (mu_(lambda x, y: 1)/el(lambda x, y: 1))**2)
row('turn-ways', 'by the root', '209.4', (mu_(lambda x, y: sqrt(x*y))/el(lambda x, y: sqrt(x*y)))**2)
row('turn-ways', 'the count', '206.587', r0)
row('turn-ways', 'the mean of the square, muon', '129.4', 9*963/67)
row('turn-ways', 'tau', '1599', 27*3969/67)
row('turn-ways', 'v, GeV', '0.36', GEV*S/67)
row('turn-ways', 'light for each', '0.19', GEV*sq(36**2 - 16))
row('turn-ways', 'one mean for both, MeV', '5.3', me*S/67**2)
row('turn-ways', "each network's own dock links", '1046', r0*(36*36/(36*16))**2)
row('turn-ways', 'one way, eV', '114', 510998.95/67**2)
row('turn-ways', "one of the relic's, 1e9 GeV", '7.6', MA/31104**2/1e9)
row('turn-ways', 'neutral, 1e-6 eV', '8', vG**2/MA*1e15)
row('turn-ways', 'the cloud of the muon, MeV', '0.09', 105.6583755*(1 - r0/mu))
row('turn-ways', 'MeV', '1.022', 2*me)
row('turn-ways', 'the electron at least, MeV', '0.005', me**2/52.8)
row('turn-ways', 'left for motion', '0.782', 1.29333 - 0.511)
row('turn-ways', 'the two taus, GeV', '0.1', 2*1.777**2/62.6)
row('turn-ways', 'kinetic energy', '1.88', 2*0.938272)
row('turn-ways', 'going on', '2.81', 3*0.938272, within=0.6)
row('turn-ways', 'of', '3.75', 4*0.938272)
row('turn-ways', 'of a way', '0.12', 13.6/113.2)
row('routes-count-flux', "the muon's network, core only", '99', 107 - 8)
row('routes-count-flux', "the tau's network, core only", '135', 147 - 12)
row('interior-one-state', 'degrees', '109.5', degrees(acos(-1/3)))
row('closure-first-power', 'with ten ways the proton heavier, %', '23', 100*(100/81 - 1))
SV = chain.QUARK


def tb(q):
    chain.QUARK = q
    x = chain.quark_ratios()
    chain.QUARK = SV
    return x[0][2]/x[1][2]


def Mb(q):
    chain.QUARK = q
    x = chain.quark_ratios()
    chain.QUARK = SV
    return x


row('closure-first-power', "eight ways of the top's open string, m_t/m_b", '58.7', out(stop=27*164)['tb'])
try:
    chain.QUARK = [86, 1134, 4482]
    q1 = chain.Point()
    row('closure-first-power', 'one way more, m_H', '129.2', q1.Mh*GEV)
finally:
    chain.QUARK = SV
row('masses-information', 'mixture, ppm', '17.6', 1e6*a*a*(1 - a)/3)
row('masses-information', 'alpha^3, 1e-7', '3.9', a**3*1e7)
row('masses-information', "the join's, 1e-5", '1.76', 1e5*a*a*(1 - a)/3)
row('masses-information', "the muon's half, 1e-4", '4.4', 3*ae/16/pi*1e4)
row('masses-information', "the muon's errors", '0.5', (mu - 206.7682827)/sm)
row('masses-information', '%, 1e-6', '1', 100*(mu/206.7682827 - 1)*1e6)
row('masses-information', "the tau's errors", '0.7', (ta*me - 1776.93)/0.09)
row('masses-information', '%', '0.0038', 100*(ta*me/1776.93 - 1))
row('masses-information', "the proton's errors", '0.4', (chain.PROTON - 1836.1526734241)/3.13e-8)
row('masses-information', '%, 1e-10', '7', 100*(chain.PROTON/1836.1526734241 - 1)*1e10)
row('masses-information', 'v', '-33', (vG - 246.21965)/6e-5, within=0.6)
row('masses-information', 'M_W', '-0.2', (p.MW*GEV - 80.3626)/0.0077)
row('fixing-rule', 'the doublet settled: electron', '59', 67 - 8)
row('fixing-rule', 'muon', '891', 9*99)
row('fixing-rule', 'tau', '3753', 27*139)
row('fixing-rule', 'v as the count', '319', COUNT*(67/59)**2)
row('fixing-rule', "with the pair's operators alone", '49', GEV*sq(36**2*16 - 16))
row('fixing-rule', 'left', '2916', 36**3/16)
row('fixing-rule', 'g', '1.0021', (2915/2912)**2)
row('fixing-rule', 'one outcome stored, v higher, %', '0.034', 100*((S + 8)**2/S**2 - 1))
row('fixing-rule', 'the 3 alone', '1.0001', (36**3/(36**3 - 3))**2)
row('fixing-rule', 'one first power', '1.0010', 46640/46592)
row('fixing-rule', 'an unmeasured link', '2.25', (36/24)**2)
# the light quarks with other weights of a step
sud = lambda x, y: 2*x/(1 + y)
OWN_WEIGHT = chain.STEP_WEIGHT
f0 = sud(*(lambda d, u: (d[1]/d[0], u[0]/d[0]))(p.d_, p.u))


def light(weight):
    chain.STEP_WEIGHT = weight
    q = chain.quark_ratios(p.top_scale)
    chain.STEP_WEIGHT = OWN_WEIGHT
    return our('m_s/m_ud')*sud(q[1][1]/q[1][0], q[0][0]/q[1][0])/f0


row('fixing-rule', 'm_s/m_ud', '27.22', light(OWN_WEIGHT))
row('fixing-rule', 'one first power', '27.36', light(46640/46592))
row('fixing-rule', "the weight of a mass", '27.50', light(1.0))
row('fixing-rule', 'the 3 alone left out', '27.48', light((S/(S - 3))**2))
row('fixing-rule', 'm_c/m_ud', '320', our('m_s/m_ud')*our('m_c/m_s'))
row('fixing-rule', 'errors of the latest mean', '-1.7', (our('m_s/m_ud') - 27.287)/0.0386)
row('fixing-rule', "of the electron's unit", '0.9943', S**(-2)/(1/67**2/p.v))
row('fixing-rule', 'above v, %', '0.57', 100*(COUNT/246.21965 - 1))
k = 246.21965/COUNT
row('fixing-rule', 'the electron, %', '0.566', 100*(1 - k))
row('fixing-rule', 'the muon, %', '0.653', 100*(1 - k*r0/206.7682827))
row('fixing-rule', 'the tau, %', '0.345', 100*(k*sq(3969)/3477.365 - 1))
row('fixing-rule', 'the proton, %', '0.564', 100*(1 - k*sq(2871)/1836.152673426))
row('mass-order-zero', 'the dressing at one end', '1.0339', 1/sqrt(2*OWN['s2_Ma']))
row('mass-order-zero', "the relic's mass, 1e12 GeV", '9.822', MA/864**2/1e12)
row('mass-order-zero', 'taken on ticks, 1e15', '1.8', MA*(36/(9*256))**2/1e15)
row('mass-order-zero', 'on 46640', '0.44', (31104/S)**2)
row('mass-order-zero', 'on 36^3', '0.44', (2/3)**2)
# clouds
A = 3*a/2/pi
run = lambda x, y: quad(lambda l: 3/2/pi*a/(1 - chain.electron_pairs(exp(l)) - chain.pairs_below(exp(l), mu)),
                        log(x), log(y), epsrel=1e-8)[0]
own = lambda m: 3/8/pi*a/(1 - chain.electron_pairs(m) - chain.pairs_below(m, mu))
row('closure', 'every count with its photon cloud', '206.587', r0)
row('closure', 'or none, each at its pole', '206.588', r0*exp(3/8/pi*(ae - a)))
one = r0*exp(-run(1.5, mu) - A*log(1.5))
row('closure', 'or none, at one scale', '202.8', one)
W_ = 0.616
row('closure', 'the waves below alone, %', '0.13', 100*A*(W_ - 0.25))
row('closure', 'in errors, 1e4', '6', A*(W_ - 0.25)*mu/sm/1e4)
T0 = sq(3969)*me
end = lambda E: T0*exp(own(ta) + run(ta, E))
mp = chain.PROTON
mH = p.Mh
row('closure', 'the tau, its own pole', '1795', end(ta))
row('closure', 'the tau, at m_H', '1822', end(mH), within=0.6)
row('closure', 'the tau, at the nucleon', '1791', end(mp))
row('clouds', 'the tau, no end', '1793', T0)
row('clouds', 'the tau, one bit (some)', '2140', end(MA/GEV), within=30,
    note='with leptons alone in the running')
row('closure', 'one scale, the pole of the tau', '208.8', r0*exp(own(mu) + run(mu, ta)))
row('closure', "the muon's one photon, %", '0.088', 100*(exp(3/8*ae/pi) - 1))
row('closure', "the tau's light, %", '-0.90', 100*(ta/sq(3969) - 1),
    note='by the measured mass: %.3f'%(100*(3477.365/sq(3969) - 1)))
row('clouds', "the tau's light, %", '-0.90', 100*(ta/sq(3969) - 1))
row('closure', "the photons at the proton's slots, ppm", '18.4', 1e6*(1 - mp/sq(2871)))
row('clouds', "the muon's end, 1e-6", '-3', (206.7682827 - mu)/mu/A*1e6, within=0.6)
row('clouds', 'its error, 1e-6', '6', sm/mu/A*1e6)
x = (1776.93 - ta*me)/1776.93/(A*1.0)
row('clouds', "the tau's end", '0.99', exp(x))
row('clouds', 'its error', '0.01', 0.09/1776.93/A)
row('clouds', 'as alike, e-folds', '0.011', -x)
row('clouds', 'error', '0.015', 0.09/1776.93/A)
row('clouds', 'an end at its own pole', '2.82', log(ta/mu))
row('clouds', 'e-folds', '137.0', 1/a)
row('clouds', 'half way', '68.5', 1/2/a)
row('clouds', 'off by, power of ten', '43.8', 2*(1/a - 86.6)/log(10))
row('clouds', 'chance', '0.63', 1 - exp(-1))
row('clouds', 'the muon heavier, %', '0.35', 100*A)
row('clouds', 'errors, 1e5', '1.6', A*mu/sm/1e5)
row('clouds', 'alpha/pi lower, errors (tens)', '370', A*ae/pi*mu/sm, within=10)
row('clouds', 'once more, errors 1e3', '1', A*a*mu/sm/1e3)
row('clouds', 'on the cloud as it is, %', '0.17', 100*A*(0.740 - 0.25))
row('clouds', 'a half at 2.68, %', '0.34', 100*(exp(A*log(2.68)) - 1), within=1)
row('clouds', 'errors, 1e5', '1.5', A*log(2.68)*mu/sm/1e5)
row('clouds', 'recorded at both ends, 1e4 errors', '-4', (r0 - 206.7682827)/sm/1e4)
row('clouds', 'a way dearer, own pole, %', '1', 100*(end(ta)/ta/me - 1))
row('clouds', 'at the Higgs boson, %', '2.5', 100*(end(mH)/ta/me - 1))
row('clouds', 'no end, %', '0.9', 100*(T0/ta/me - 1))
row('clouds', "the muon's light at the nucleon, %", '0.8', 100*(exp(run(mu, mp)) - 1))
row('clouds', 'at the tau, %', '1.0', 100*(exp(run(mu, ta)) - 1))
row('clouds', 'at the Higgs boson, %', '2.6', 100*(exp(run(mu, mH)) - 1), within=1)
# the end of the color cloud: the count taken at each body's own pole in the place of the slot
q = p.q
for n, m, k, pr in (('charm, m(m)', p.mc, p.u[1], '1.2'), ('bottom, m(m)', p.mb, p.d_[2], '1.6'),
                    ('top, the pole', p.Mt, p.u[2]/p.top_scale, '2.4')):
    row('clouds', 'color to its own mass, the count over it: ' + n, pr, k*p.unit/m)
row('clouds', 'light over 1/m_p, 1e-25 s', '7.0', 6.582119569e-25/0.938272*1e25)
row('clouds', "the top's life, 1e-25 s", '4.6', 6.582119569e-25/1.42*1e25)
row('clouds', 'the chance', '0.78', 1 - exp(-1.42/0.938272))
up = p.ph.lnm
jn = 5/(8*pi)/p.ph.inv(mp)*2/3/3
cs = lambda E: our('m_c/m_s')*exp(up(E, mp, 2/3) - up(E, mp, 1/3) + jn)
row('clouds', "m_c/m_s, the quarks' light at the Higgs boson", '11.84', cs(mH))
row('clouds', 'errors', '3', (cs(mH) - 11.739)/0.0314)
row('closure', 'the strange quark at its count, errors too much', '82', (125.883 - 92.912)/0.40,
    within=0.6)
row('closure', 'the top at its count, errors too much', '560', (404.13 - 172.356)/0.4165, within=6)
row('closure', 'the weak force in the ratio, errors, without', '0.5', 1.06e-8/2.2247e-8)
row('closure', 'with', '1.1', (1.06e-8 + 1.4e-8)/2.2247e-8)
row('closure', 'four other answers, bits', '2.32', log2(5))
row('clouds', 'six answers, bits', '2.58', log2(6))
row('closure', 'eV over 0.016, 1e3', '4', 70/0.0164/1e3)
for n, pr in (('W', '-0.59'), ('Z', '-0.41'), ('top', '0.38')):
    row('clouds', 'v with the cutoff at the ' + n + ', %', pr, Q['at'][n], within=1.5 if n == 'top' else 0.52)
row('clouds', 'the longer waves included, errors', '1.1', (27.33 - 27.287)/0.0386)
row('quark-clouds', 'the moments of a neutral whole, quarks one charge radius (4.0/m_p) apart, up against down, %', '0.1',
    100*3/(2*pi*137.036)*(4/9 - 1/9)*quad(lambda x: (1 - sin(x)/x)/x, 1e-9, 4.0)[0])
row('clouds', "the top at the charm quark's end, m_H low by, errors", '38', 2.6/0.0683, within=0.7)
row('clouds', "v's cutoff over the Higgs boson's mass", '1.012', Q['cutoff']/125.086)
row('clouds', 'its error', '0.005', 0.000068/0.0129)
row('clouds', 'the place of alpha_s = 2 alpha, by color', '0.97', 1/sqrt(1.0639))
row('clouds', "the place of the neutrinos' operator", '0.998', 26.52/26.57)
sky = our('omega_c')/our('omega_b')
row('masses-information', 'Omega_c/Omega_b over the measured, %', '0.17', 100*(sky*0.022485/0.1193 - 1))
row('masses-information', 'the same in errors', '0.1', (sky*0.022485/0.1193 - 1)/0.0112)
close()
