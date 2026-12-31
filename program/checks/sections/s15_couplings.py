"""Sec. S15, the couplings at the bit scale and the weak dressing: alternatives, sensitivities, and what the data ask
for. The runs of the whole program at other settings are in coupling_runs.py.
"""
from fractions import Fraction as F
from math import exp, log, log10, pi, sqrt

from scipy.integrate import quad

from coupling_runs import Q
from scheme_runs import chain, H
from ledger import close, row
from ours import AINV, AL, base, LNT, MA, our


p = base()
e2 = 4*pi/104.689
d = 3/(16*LNT)
lam = 8/3*LNT
inv, invs, s2a, y = p.at_Ma
g1, g2, g3, yt = y[0]*0.6, y[1], y[2], y[3]
# p:couplings
row('couplings', 'M_a, 1e18 GeV', '7.33', 12.20890/sqrt(4*LNT))
row('couplings', '1/alpha', '104.689', 48.952 + 55.737)
row('couplings', 'alpha_2 over alpha', '2.139', 104.689/48.952)
row('couplings', 'sin^2 at M_a', '0.4676', 48.952/104.689)
row('couplings', '1/alpha_s at the measured couplings', '52.368', Q['meas_invs'], within=5,
    note='our own run from the measured angle')
row('couplings', 'alpha_s(M_Z) that puts the relation at M_a', '0.11885', 0.1185
    + (52.368 - 104.689/2)/Q['slope_als'], within=6)
row('couplings', 'the same at M_Pl', '0.1306', Q['als_MPl'] - Q['als_Ma'] + 0.11885, within=2)
row('couplings', 'at the reduced M_Pl', '0.0996', Q['als_red'] - Q['als_Ma'] + 0.11885, within=1.5)
l = log(MA/246.21965)
row('couplings', 'e-folds from M_a to v', '37.93', l)
a2 = AINV/2 - 5*l/2/pi - 3*pi/4/LNT - 9.574/2
row('couplings', 'what the charges add below v', '9.57', AINV - 127.462)
row('couplings', '1/alpha_2 at v', '30.15', a2)
row('couplings', '1/alpha_s at v, one loop', '10.40', AINV/2 - 53*l/12/pi - 9.574/2)
row('couplings', 'sin^2 at v', '0.2365', a2/(AINV - 9.574))
# G from the measured couplings. FLAG 2024 has 0.1183(7).
s = lambda als, at: exp(Q['slope_lnG']*(at - als))
row('couplings', 'alpha_G over the measured, first way, at 0.1183', '1.054', s(0.1183, 0.11885))
row('couplings', 'second way, at 0.1183', '1.012', s(0.1183, 0.11842))
row('couplings', 'M_a, first way', '7.142', 7.33218/sqrt(s(0.1183, 0.11885)), within=2)
row('couplings', 'M_a, second way', '7.289', 7.33218/sqrt(s(0.1183, 0.11842)), within=2)
row('couplings', 'with 0.1185, first', '1.033', s(0.11851, 0.11885), within=2.1)
row('couplings', 'with 0.1185, second', '0.991', s(0.11851, 0.11842), within=1.1)
row('couplings', "FLAG's 0.0007 in the ratio", '0.071', Q['slope_lnG']*0.0007*1.054, within=2.1)
row('couplings', 'alpha_G, 1e-45', '1.846', p.alpha_G*1e45*1.054)
row('couplings', 'its error', '0.145', p.alpha_G*1e45*sqrt(0.071**2 + 0.041**2 + 0.012**2 + 0.003**2), within=1)
G0 = Q['lat_G']['0']
row('couplings', "G from color", '1.064', G0)
row('couplings', 'in errors of G', '2910', (G0*6.67430/6.674242 - 1)/2.2e-5, within=6, note='tens')
row('couplings', 'alpha_s by lattice QCD', '0.1185', Q['lat_als']['0'])
row('couplings', 'the two sides of the relation at the scale of light, %', '0.08',
    100*Q['slope_als']*(p.alpha_s - Q['lat_als']['0'])/invs)
row('couplings', 'its error, %', '0.07', 100*0.5*0.049*Q['slope_lnM_inv']/invs)
sl = Q['lat_slope']
row('couplings', "the ratio's 2.3% in G, %", '5', 100*(exp(0.023*sl) - 1))
Gx = lambda r: G0*exp(-sl*(r/0.3620 - 1))
row('couplings', 'sqrt(8 t0) Lambda3', '0.708', (0.433/0.011**2 + 0.426/0.010**2)/(1/0.011**2
        + 1/0.010**2)*sqrt(8)*0.5831, within=1.1)
row('couplings', 'over the nucleon', '0.3620', 0.7077*1.0003/1.9552, within=1.6)
row('couplings', 'with 1.947', '0.364', 0.708/1.947)
row('couplings', 'G then', '1.06', Gx(0.708/1.947), within=0.6)
row('couplings', "FLAG's Lambda over the nucleon", '0.360', 338/938.272)
row('couplings', 'G then', '1.07', Gx(338/938.272))
row('couplings', 'alpha_s lower by', '0.0001', Q['dals_dx']*(1 - 338/938.272/0.3620))
row('couplings', 'the top falls by, GeV', '0.05', Q['dMt_dx']*(1 - 338/938.272/0.3620))
row('couplings', 'the Higgs boson by, GeV', '0.01', Q['dMH_dx']*(1 - 338/938.272/0.3620))
row('couplings', "ALPHA's 344.4 MeV", '0.367', 344.4/938.272)
row('couplings', 'G then', '1.03', Gx(344.4/938.272))
row('couplings', "G with alpha_s = 0.1170, from color", '1.23', Q['lat_G_1170'])
row('couplings', 'its error', '0.11', Q['lat_G_1170']*Q['slope_lnG']*0.0009)
ROAD = H['top 172.36']
row('couplings', 'the scale by M_Z/v and the top', '0.998', ROAD['lattice'], within=1.5)
row('couplings', 'G', '1.005', ROAD['lattice']**(-2), within=2)
row('couplings', 'with our own share', '1.016', ROAD['own']**(-2), within=1.5)
row('couplings', 'with the e+e- data', '0.961', ROAD['e+e-']**(-2), within=1)
row('couplings', 'the share asked for', '0.0278', ROAD['share asked'])
# p:couplings-two-readings
row('couplings-two-readings', 'half of the split', '3.399', 3*pi/4/LNT)
row('couplings-two-readings', 'measured', '3.393', (55.737 - 48.952)/2)
row('couplings-two-readings', 'step 55.74 to 52.37', '3.37', 55.74 - 52.37)
row('couplings-two-readings', 'step 52.37 to 48.95', '3.42', 52.37 - 48.95)
row('couplings-two-readings', 'next order, %', '0.65', 100*2*g2/8/pi**2)
row('couplings-two-readings', "SU(5)'s line at the hypercharge", '50', 48.95 + (52.37 - 48.95)*(1.5 - 0.5)/2.5)
row('couplings-two-readings', 'where it has', '33', 0.6*55.74)
row('couplings-two-readings', 'strength of W and Z after the dressing', '2.07', 0.75*2.139
    + 0.25*104.689/55.737)
at = lambda k: Q['s2_n'][k]
row('couplings-two-readings', 'sin^2 at M_a, half as large', '0.484', 0.5 - e2*d/2)
row('couplings-two-readings', 'sin^2 at M_Z, half as large', '0.244', at('0.5'))
row('couplings-two-readings', 'alpha_s(M_Z), the photon moved', '0.099', Q['als_photon_moved'], within=0.6)
row('couplings-two-readings', 'share of such a move in the data', '0.02',
    (1/0.11851 - 1/0.1191263)/(1/Q['als_photon_moved'] - 1/0.1191263))
row('couplings-two-readings', 'its error', '0.02', 0.00049/0.11851**2/(1/Q['als_photon_moved'] - 1/0.1191263))
row('couplings-two-readings', 'delta', '0.2705', d)
row('couplings-two-readings', 'sin^2 at the measured couplings', '0.467530', 0.5 - e2*d)
row('couplings-two-readings', 'with the next order', '0.46774', 0.5 - e2*d*(1 - 2*4*pi/48.952/8/pi**2))
row('couplings-two-readings', 'the run-up', '0.467593', 48.952/104.689, within=5)
row('couplings-two-readings', "the measured angle's delta", '0.2700', (0.5 - 0.467593)/e2)
# the cloud of the opened qubit
f = lambda x: (x*x + 2)/(x*sqrt(x*x - 1))*log(x + sqrt(x*x - 1)) - log(2*x)
row('couplings-two-readings', 'the cloud', '1.00', f(lam))
row('couplings-two-readings', 'lambda', '1.85', lam)
row('couplings-two-readings', 'q^2/16 lambda^2 at the Z, 1e-36', '3', (91.19/MA)**2/16/lam**2*1e36, within=0.6)
row('couplings-two-readings', 'the W off the speed of light by, 1e-5', '7',
    0.15*2*g2/8/pi**2*d*4*pi/inv/s2a*1e5, within=0.6)
for k, pr in (('0', '24'), ('-3.3', '100'), ('-0.7', '40')):
    row('couplings-two-readings', 'M_Z higher with the cloud at %s, MeV'%k, pr, Q['dMZ'][k], within=2
        if k == '-3.3' else 0.52)
row('couplings-two-readings', 'delta with its cloud', '0.2687', d*(1 - 2*g2/8/pi**2))
row('closure-dressing', "the neutrinos' step, 1.0339^2", '1.069', 1/2/s2a)
for lx, pr in ((8/3, '0.19'), (2*LNT, '0.36'), (log(3), '0.46'), (1, '0.50'), (4/3*LNT, '0.54')):
    row('closure-dressing', 'delta with lambda = %.4f'%lx, pr, 1/2/lx)
row('closure-dressing', 'errors away, the nearest', '30', (0.2700 - 3/16)/0.0028, within=1)
Z = 4 + 3*exp(-lam/4)
row('closure-dressing', 'a mixture lower by, temperatures', '0.39', log(Z/4))
w = 4/Z
pt = exp(-lam/4)/Z
row('closure-dressing', 'singlet weight in a bath', '0.68', w)
bath = 2*((w - pt)/4/lam + pt/4)
row('closure-dressing', 'its response', '0.208', bath)
row('closure-dressing', 'sin^2 then', '0.237', at('0') - (at('0') - at('1'))*bath/d)
row('closure-dressing', "color's response", '0.1348', 4/27/log(3))
row('closure-dressing', 'two sites, color', '-0.2697', -8/27/log(3))
row('closure-dressing', 'two sites, weak', '-0.5410', -2*d)
row('closure-dressing', 'even spacing, % of a step', '0.3', 100*abs(8/27/log(3) - d)/d)
row('closure-dressing', 'G too high, at least', '2.9', exp(2*4*pi*0.060/Q['slope_lnM_inv']), within=0.6)
row('closure-dressing', 'coupled two by two', '11', exp(2*4*pi*0.1348/Q['slope_lnM_inv']))
for l_, q, k, pr in (('closure-dressing', 'two ways in four spins', '4/3', '0.223'),
                     ('closure-dressing', 'three ququarts to two pairs', '1.2', '0.226'),
                     ('closure-dressing', 'weights 4^-4 and 3^-6', '1.4802', '0.219'),
                     ('closure-dressing', 'two to a cube', '2', '0.205'),
                     ('closure-dressing', 'the shared chain severed too', '0.8', '0.237'),
                     ('closure-dressing', 'a (3,3) chain shared', '2/3', '0.240'),
                     ('closure-dressing', 'one qutrit beside each ququart', '8/7', '0.228'),
                     ('closure-dressing', 'two ticks to a chain', '0.5', '0.244'),
                     ('closure-dressing', 'no tick between qutrits', '4/3', '0.223'),
                     ('closure-dressing', 'a quarter of the nodes', '0.5', '0.244'),
                     ('stiffness-ways', 'the sixth alone', '-1/6', '0.262'),
                     ('stiffness-ways', 'a field along the link', '-1', '0.28'),
                     ('stiffness-ways', "the photon's part too", '-1/12', '0.260'),
                     ('stiffness-ways', 'less the sixth', '5/6', '0.236'),
                     ('stiffness-ways', 'two thirds', '2/3', '0.240'),
                     ('stiffness-ways', 'a third', '1/3', '0.249'),
                     ('stiffness-ways', 'a quarter', '0.25', '0.251'),
                     ('stiffness-ways', 'half at most', '0.5', '0.244'),
                     ('stiffness-ways', 'no response', '0', '0.258')):
    n = eval(k)
    row(l_, 'sin^2(M_Z), ' + q, pr, at('0') + (at('1') - at('0'))*n + n*(n - 1)*Q['s2_curv'])
row('stiffness-ways', 'alpha_s with it', '0.123', Q['als_sixth'])
row('stiffness-ways', "the neutrinos' step", '0.99', 1/2/(0.5 + (0.5 - s2a)/6))
row('stiffness-ways', "color's weight over the weak one at the top, measured", '3.2', 1.16563**2/0.64779**2)
al3 = Q['three_alpha_lnM']
row('stiffness-ways', 'with 3 alpha, G too large by 10 to the', '11', 2*al3/log(10), within=1)
row('stiffness-ways', '1/g^2', '4.2', invs/4/pi)
row('stiffness-ways', 'walkers, at 0.1189, %', '-0.04', Q['walk']['0.1189'], within=8,
    note='over the two runnings of g3')
row('stiffness-ways', 'at 0.1171, %', '0.2', Q['walk']['0.1171'], within=0.6)
s0 = e2*d
row('stiffness-ways', 'both walks: alpha_s over alpha', '2.11', 1 + 10/9)
row('stiffness-ways', 'sin^2 at M_a', '0.441', 9/19 - s0)
row('stiffness-ways', 'all three', '2.78', 1 + 16/9)
row('stiffness-ways', 'sin^2', '0.33', 9/25 - s0)
row('stiffness-ways', "the neutrinos' step with a magnet's sign", '1.07', 1/2/s2a)
row('stiffness-ways', "sin^2 at M_a with a charge's", '0.53', 1 - s2a)
row('stiffness-ways', 'cost', '0.94', 1/2/(1 - s2a))
row('stiffness-ways', 'neutrinos heavier by, %', '14', 100*((1 - s2a)/s2a - 1))
row('stiffness-ways', 'area in bits', '0.87', (2*s2a)**2)
row('stiffness-ways', 'with the second sign', '1.13', (2*(1 - s2a))**2)
row('stiffness-ways', 'to open the qubit, bits', '0.29', 1/lam**2)
row('stiffness-ways', 'x', '0.13', 4*e2*d)
B = 1/2/e2
row('stiffness-ways', 'the second pole', '1.91', lam*sqrt(1 + d/B))
row('stiffness-ways', 'its weight, %', '6', 100*d/B/(1 + d/B))
row('stiffness-ways', "the W's mass from a step", '0.26', sqrt(g2/2/lam))
row('stiffness-ways', 'an insertion more, power of ten', '-33', 2*log10(246.22/MA))
# the scheme and the end of the loops
row('walk-cloud-scale', "the cutoff's place, 1e-6", '6', 2.2e-8/(1.5*AL/pi)*1e6)
u = 0.374**4*3/16/pi**2
ug = 3*(2*0.507**4 + (0.507**2 + 0.474**2)**2)/256/pi**2
row('scheme-tick', "the top's unit, 1e-4", '3.73', u*1e4, within=2)
row('scheme-tick', "the vectors' unit, 1e-4", '4.32', ug*1e4)
row('scheme-tick', 'constant, 1e-4', '-1.99', -1.5*3.73 + 5/6*4.32)
row('scheme-tick', 'coefficient of c, 1e-5', '-5.9', 10*(3.73 - 4.32))
row('scheme-tick', 'slope at lambda = 0, 1e-4', '1.2', 2*chain.K1*(3/16*(2*g2**2 + (g2 + g1)**2) - 3*yt**2)*1e4)
row('scheme-tick', 'c = 0.22, 1e-4', '-2.1', -1.99 - 0.59*0.220)
row('scheme-tick', 'c = 3.18, 1e-4', '-3.9', -1.99 - 0.59*3.18)
b3, b1, b2, tot = -7, F(41, 6), F(-19, 6), 0
row('knitting-own-matching', 'b3 - b_em/2', '-8.83', float(b3 - (b1 + b2)/2))
row('knitting-own-matching', 'vectors', '-7.33', -11 + 22/6)
row('knitting-own-matching', 'fermions', '-1.33', 4 - (20/3 + 4)/2)
row('knitting-own-matching', 'scalars', '-0.17', -1/6)
eg = 0.5772156649
row('knitting-own-matching', 'mu for T/(1+T)', '0.75', exp(-eg/2))
row('knitting-own-matching', 'what the data leave in ln mu^2', '0.02', 0.015/(8.8333/4/pi))
row('knitting-own-matching', '9 alpha_s/16 pi^2', '0.0011', 9/invs/16/pi**2)
row('knitting-own-matching', 'fourth order, 1e-10 c', '3', (g3/16/pi**2)**3/4/pi*1e10)
row('knitting-own-matching', 'second number', '-13', -21 + 8)
row('knitting-own-matching', 'a scale would ask for', '-3.7', -26/7)
gp = g1
row('knitting-own-matching', '1/6 pi', '0.053', 1/6/pi)
row('knitting-own-matching', 'lambda_H(M_a), 1e-4', '-2.9', -(3*g2**2 + 2*g2*gp + gp**2)/128/pi**2*1e4)
row('knitting-own-matching', "the neutrinos' operator, %", '0.31', 100*(5*g2 + 3*gp)/64/pi**2)
row('knitting-own-matching', "G from color in DR-bar", '0.99', Q['lat_G_dr_bar'])
row('knitting-own-matching', 'the factor that the values ask for', '-0.1', H['latest'][0])
row('knitting-own-matching', 'its error', '0.2', H['latest'][1])
row('knitting-own-matching', 'DR-bar raises chi^2 by some', '40', H['latest'][2], within=2)
row('knitting-own-matching', 'M_W then', '80.327', H['held'][0])
row('knitting-own-matching', 'm_t', '171.2', H['held'][1])
row('knitting-own-matching', 'm_s', '91.7', H['held'][2])
row('knitting-own-matching', 'slope from M_Z to M_a', '77.9', 2*log(MA/our('M_Z')), within=0.5)
V = quad(lambda x: 6*x*(1 - x)*log(1 + x*(1 - x)), 0, 1)[0]
row('knitting-own-matching', 'a mass M_a in the lines', '0.18', V)
row('knitting-own-matching', 'MS at', '2.66', exp((log(4*pi) - eg)/2))
for q, k, pr in (('MS, high', 'als_MS', '0.144'), ('leave -1', 'als_-1', '0.109'),
                 ('ln 4, high', 'als_ln4', '0.135')):
    row('knitting-own-matching', 'alpha_s(M_Z), ' + q, pr, Q[k] - 1.3*(Q['als_Ma'] - 0.11885), within=1)
row('knitting-own-matching', 'alpha_s(M_Z) by the relation', '0.1191', p.alpha_s)
row('strength-reasoned', 'alpha(0) by lattice QCD, m_p/m_e, and G, over the count', '0.9993',
    1 - 2*Q['slope_als']*(p.alpha_s - Q['lat_als']['0'])/AINV, within=0.6)
w_ = chain.run_sm(p.y, p.Mt/p.G, 246.21965)
i_, j_, k_ = chain.inverse_alphas(w_)
row('couplings', 'the full running, 1/alpha_2', '30.13', i_*k_)
row('couplings', '1/alpha_s', '9.61', j_)
row('couplings', 'sin^2', '0.2364', k_)


def seven(angle):
    """chi-squared of the seven measured values of the weak angle at the Z, all given by one effective angle; the
    asymmetries of the bottom and the charm quark share an error, with the correlation 0.15 (lepewwg2006)"""
    x = 1 - 4*angle
    A = 2*x/(1 + x*x)
    d = [(v - m)/e for v, m, e in ((angle, 0.231522, 0.000193), (angle, 0.2324, 0.0012), (A, 0.1465, 0.0033),
         (A, 0.1513, 0.0021), (0.75*A*A, 0.0171, 0.0009))]
    b, c = (0.75*A*our('A_b') - 0.0996)/0.0016, (0.75*A*our('A_c') - 0.0707)/0.0035
    return sum(y*y for y in d) + (b*b + c*c - 0.3*b*c)/(1 - 0.0225)


h_ = 1e-5
m_ = min((0.2310 + 1e-6*i for i in range(1500)), key=seven)
row('reading-weak-table', 'the angle that fits best', '0.23151', m_)
row('reading-weak-table', 'its error', '0.00013', h_*sqrt(2/(seven(m_ + h_) - 2*seven(m_) + seven(m_ - h_))))
row('reading-weak-table', 'its chi-squared', '10.6', seven(m_))
row('reading-weak-table', 'our angle', '0.23159', base().Z['angle'])
row('reading-weak-table', 'our chi-squared', '11.0', seven(base().Z['angle']))
close()
