"""Sec. S9 (Fields)."""
import math
from math import atan, cos, exp, log, pi, sin, sqrt, tan

import numpy as np
from scipy.integrate import quad
from scipy.special import erf

from ledger import bound, close, row
from ours import AINV, ALPHA, by_color, chain, CLOSED, MA, MUON
from rules import LMEV, ME, neutrinos, NT, O, P, TAU_E


hb = 6.582119569e-25
HBC = 1.973269804e-16
V = 246.22
AGE = 13.81e9*3.15576e7
yMa = np.array(P.at_Ma[3], float)
s2a = float(P.at_Ma[2])
L_MA = log(MA)
# p:reading-premises, the strength of each term
y = chain.run_sm(yMa, P.Ma/P.G, P.Mt/P.G, dense=True)
T = np.linspace(2*log(P.Mt/P.G), 2*log(P.Ma/P.G), 2000)
Y = np.array([y.sol(t) for t in T])/(4*pi)
for nm, i, pr in (("(5/3) g'^2 over 4 pi", 0, '0.0305'), ('g_2^2 over 4 pi', 1, '0.0335'),
                  ('g_3^2 over 4 pi', 2, '0.1085'), ('y_t^2 over 4 pi', 3, '0.0705')):
    bound('reading-premises', nm, pr, Y[:, i].max()*(0.11851/O['als'] if i == 2 else 1))
bound('reading-premises', 'lambda_H', '0.14', Y[:, 6].max()*4*pi)
r2 = (V/MA)**2
row('reading-premises', 'a count of 67^4 in dimension six', '2e-26', 67**4*r2)
row('reading-premises', 'a term of dimension six per unit', '1.1e-33', r2)
m3 = float(P.nu['m'][2])*ME
MI = MA/(2*s2a)
row('reading-premises', "unitarity's bound for the operator (GeV)", '9e15', 4*pi*V**2/sqrt(3)/m3)
row('reading-premises', 'J = 1/2 reaches one half at (GeV)', '1.0e16', 8*pi*V**2/3/m3)
row('reading-premises', 'J = 0 at (GeV)', '1.4e16', 8*pi*V**2/3/m3*sqrt(2))
row('reading-premises', '|Y| of one state', '134', 2*67)
row('reading-premises', 'M_A/67^2 (GeV)', '1.7e15', MI/67**2)
row('reading-premises', 'M_a over 2 sin^2 theta_W, over the two Casimirs', '1.000', MI/MA/(1/sqrt(2*s2a))**2)
r = P.lam_nu and O['D31'] and float(P.r_run*P.r_match)
row('reading-premises', 'the factor r at our own masses', '0.7650', r)
row('reading-premises', 'the factor r as printed', '0.7650', r,
    note='the factor of the measured masses of the top and the Higgs boson; that of our own masses, eq:nuscale, '
    'is 0.7650')
row('reading-premises', 'the scale without the loops (meV)', '35', LMEV/r)
row('reading-premises', '67^2/16 pi^2', '28', 67**2/16/pi**2)
twoC = 2*m3/r/O['v']**2
row('reading-premises', 'm_H^2 (2 C_5)^2', '7e-26', (O['MH']*twoC)**2, note='C_5 = m_3/(r v^2) at the bit scale')
row('no-length-in-count', 'm_H^2 (2 C_5)^2', '7e-26', (O['MH']*twoC)**2, note='the same')
row('reading-premises', 'lg (2 C_5 M_a)^2/16 pi^2', '6', log((twoC*MA)**2/16/pi**2)/log(10), some=0.05)
# the operator run down from the bit scale, one loop
gm = lambda l: (lambda z: (-3*z[1] + 6*z[3] + 6*z[4] + 2*z[5] + 4*z[6])/16/pi**2)(y.sol(2*l))
at = lambda E: twoC*exp(-quad(gm, log(E/ME/P.G), log(P.Ma/P.G))[0])
row('unread-loops', '(2 C_5 E)^2/16 pi^2 at 10^15 GeV', '0.03', (at(1e15)*1e15)**2/16/pi**2,
    note='with C_5 at that energy')
row('reading-premises', '|Y| of a state of 10^14 GeV that makes the count', '0.46', sqrt(at(1e14)*1e14))
row('no-length-in-count', "C_5 over the paper's (nearly twice)", '1.9', twoC/2*MI/67**2)
row('reading-premises', '(67 v/M_A)^2', '4e-30', (67*V/MI)**2)
row('reading-premises', 'G by the square of 2.4', '5.7', 2.4**2, some=0.03)
row('reading-premises', 'w_2 - w_Y', '-0.02', (0.23118 - O['se_h'] - (float(P.s2) - O['se_h']))/0.0048,
    some=0.15)
row('reading-premises', "the splittings' scale over ours", '0.998', 26.575/LMEV, some=0.0005,
    note="26.575(64) is the global fit's own")
# p:massive-sum-continuum-limit and p:growing-mode-kernel-profile, growth of the mean e-fold in s for a rate k m^n
# l^(n-1)
u = P.Ma
te = hb/ME
l2 = 2.727
g = lambda m, k, n, l=1.0: te/(k*m**n*(l/u)**(n - 1))
mu = 206.768
row('massive-sum-continuum-limit', "the electron's e-folding time (s)", '1.6e23', g(1, sqrt(6)/4, 3, sqrt(l2)))
row('massive-sum-continuum-limit', "the muon's (s)", '1.8e16', g(mu, sqrt(6)/4, 3, sqrt(l2)))
mx = lambda k, n, l=1.0: ME*(g(1, k, n, l)/AGE)**(1/n)
row('massive-sum-continuum-limit', 'the heaviest carrier (MeV)', '37', mx(sqrt(6)/4, 3, sqrt(l2))*1e3,
    some=0.02, note='on the edge of the last digit')
row('massive-sum-continuum-limit', 'the same with the spacing out (MeV)', '51', mx(sqrt(6)/4, 3)*1e3)
row('growing-mode-kernel-profile', 'pi sqrt6/4', '1.924', pi*sqrt(6)/4)
row('growing-mode-kernel-profile', 'the heaviest body (GeV)', '5.7e6', mx(0.75, 5))
row('growing-mode-kernel-profile', 'a carrier (GeV)', '7.5e6', mx(3/16, 5))
row('growing-mode-kernel-profile', "the electron's e-fold (s)", '7e67', g(1, 0.75, 5))
row('growing-mode-kernel-profile', "at the records' spacing (GeV)", '3.8e6', mx(0.75, 5, sqrt(l2)))
row('discreteness-lorentz', 'the same', '4e6', mx(0.75, 5, sqrt(l2)))
row('massive-sum-continuum-limit', 'the same', '4e6', mx(0.75, 5, sqrt(l2)))
row('docks-sprinkling', 'lg of the e-fold at 1/M_a', '23', log(g(1, 1.924, 3))/log(10), some=0.01)
row('reading-premises', 'the weight of the mean hop below 2 l (%)', '96', 100*erf(sqrt(pi/24)*4))
# p:unread-loops
row('unread-loops', 'the shortest distance of MS-bar at M_a, times M_a', '0.68', 2*exp(-0.5772156649 - 0.5))
row('no-length-in-count', 'the same', '0.68', 2*exp(-0.5772156649 - 0.5))
row('unread-loops', 'most e-folds of energy, N_t ln2/2 pi', '5e121', NT*log(2)/2/pi)
bound('unread-loops', 'the chance to detect it with (El)^8', '1e-30', 5.3e121*1e-19**8)
i1 = 4*pi/yMa[0]
i2, i3 = 4*pi/yMa[1], 4*pi/yMa[2]
Lp = 19*log(10)
bound('unread-loops', "(5/3) g'^2 over 4 pi at 10^19 M_a, one loop", '0.22', 1/(i1 - 4.1/2/pi*Lp))
bound('unread-loops', 'g_2^2 over 4 pi', '0.021', 1/i2)
bound('unread-loops', 'g_3^2 over 4 pi', '0.020', 1/i3)
bound('unread-loops', 'the weight of a twist, lg', '-130', -2*pi*i2/log(10))
row('unread-loops', 'lg of the length where the hypercharge grows without end (1/GeV)', '-41',
    -(L_MA + i1*2*pi/4.1)/log(10))
Om = (np.arange(400) + 0.5)/400


# d^4x outside the cube |x_i| < l, and the mean of ln(1/max|n_i|)
def cube():
    n = np.random.default_rng(5).normal(size=(2000000, 4))
    n = abs(n)/np.linalg.norm(n, axis=1)[:, None]
    m = n.max(axis=1)
    return pi**2*np.mean(m**2), exp(np.mean(np.log(1/m)))


q, w = cube()
row('no-length-in-count', 'the term of a cube, times l^2', '6.10', q)
row('no-length-in-count', 'of the smooth edge', '8.75', pi**2/2*sqrt(pi))
row('no-length-in-count', 'the cube as a ball', '1.29', w)
row('near-far', 'steps until the ties end, one step in 1000 lost', '22', sqrt(1/(2*1e-3)), some=0.02)
# the walk
row('no-length-in-count', 'G m_X^4 (GeV^2)', '6e13', 6.7088e-39*(float(chain.END['mX'])*MA)**4)
th = lambda m: m/MA
row('walk-3-1', 'the top short of light', '3e-34', th(172.36)**2/2)
row('walk-spins', 'the same', '3e-34', th(172.36)**2/2)
row('acts-lorentz-group-walk', 'the electron short of light', '2.4e-45', th(ME)**2/2)
row('acts-lorentz-group-walk', 'the top', '2.8e-34', th(172.36)**2/2)
row('spacetime-walk-2', "the top's mass per tick", '2.4e-17', th(172.36))
for nm, m, pr in (('electron', ME, '6.97e-23'), ('muon', ME*mu, '1.44e-20'), ('tau', 1.77693, '2.42e-19'),
                  ('W', 80.3626, '1.10e-17'), ('Z', 91.1879, '1.24e-17'), ('Higgs boson', 125.086, '1.71e-17'),
                  ('top quark', 172.36, '2.35e-17')):
    row('spacetime-walk', 'M r of the ' + nm, pr, th(m))


def clock(t, k):
    w = math.acos(cos(t)*cos(k))
    v = cos(t)*sin(k)/sin(w)
    return (w - k*v)/(t*sqrt(1 - v*v)) - 1, v


for f, pr, pv in ((0.5, '-4e-6', '0.45'), (1, '-1.7e-5', '0.71'), (2, '-6.7e-5', '0.89'),
                  (5, '-4.2e-4', '0.98')):
    d, v = clock(0.01, 0.01*f)
    row('spacetime-walk', 'the clock at k = %g theta'%f, pr, d)
    row('spacetime-walk', 'its speed', pv, v)
row('spacetime-walk', 'at theta = 0.05, times', '25', clock(0.05, 0.05)[0]/clock(0.01, 0.01)[0], some=0.02)
row('spacetime-walk-2', 'the clock at v = 0.7', '2e-5', -clock(0.01, 0.0098)[0])
row('track-walk', 'the last term', '-8.34e-6', math.acos(cos(0.05)*cos(0.1))**2 - 0.05**2 - 0.1**2)
row('track-walk', 'against', '-8.33e-6', -0.05**2*0.1**2/3)
x = log(1/(hb/ME))
row('cloud-flight', 'ln(T/tau)', '48.1', x)
row('cloud-flight', '1 - the overlap', '3.7e-8', 1 - exp(-ALPHA/2/pi*2/3*1e-6*x))
row('body-flight', 'the same', '4e-8', 1 - exp(-ALPHA/2/pi*2/3*1e-6*x))
row('acts-lorentz-group-walk', 'e^1.1', '3.004166', exp(1.1))
row('acts-lorentz-group-walk', 'the boosted momentum', '0.748768', atan(tan(0.3)*exp(1.1)))
row('acts-lorentz-group-walk', 'two collinear bodies', '0.029994', atan(tan(0.01) + tan(0.02)))
row('acts-lorentz-group-walk', 'apart', '6e-6', 0.03 - atan(tan(0.01) + tan(0.02)))
p = 10*2.99792458e8/1.602176634e-10/MA
row('acts-lorentz-group-walk', 'a kilogram at 10 m/s (M_a)', '2.6', p)
row('acts-lorentz-group-walk', 'arctan P', '1.2', atan(p))
chi = lambda q, m: (1 - 4*m*m/(q*sqrt(q*q + 4*m*m))*math.asinh(q/2/m)*1.0)/pi
for q, pr in ((0.002, '0.002105'), (0.01, '0.04430'), (0.05, '0.2404'), (0.2, '0.3088')):
    row('many-walkers-2', 'the Dirac sea at q = %g'%q, pr, chi(q, 0.01))
row('many-walkers-2', "the zone's edge at q = 0.2", '0.0105', 2*(0.2/2/pi)/(2*pi - 0.2))
row('many-walkers-2', '3 theta/8 (%)', '0.4', 100*3*0.01/8)
a0 = float(P.at_Ma[0])
row('many-walkers-2', 'supplied below the bit scale', '32.4', AINV - a0)
row('many-walkers-2', 'left at M_a', '104.6', a0)
row('many-walkers-2', "the W's part at one loop", '-43.5', -7/2/pi*log(MA/O['MW']))
row('many-walkers-2', '1/e^2', '8.3', a0/4/pi)
D = sum(1/(3*pi)*2*q*log(P.Ma/m) for q, m in ((1, 1.0), (1, MUON), (1, TAU_E)))
row('carrier-lines', 'v over m_p, by the counts', '264', (46640/2871)**2, some=0.002)
# tab:s-whole, the columns "Count alone" and "Full"
e2 = 4*pi*ALPHA
s0 = 0.5 - 3*e2/16/log(2)
u0, d0, V0 = chain.quark_ratios(1.0)
un = (1125/67)**2*ME*1e3
ph = chain.triangle(V0)
n0 = neutrinos(k=8/81)
vc = float(chain.V_COUNT)*ME
# without what the sphalerons and the decays take: our c_sph times f_BL
LOST = chain.given.c_sph*CLOSED['n_BL']/chain.PLACES
rows = [('M_Z', '75.08', sqrt(e2)*vc/2/sqrt(s0*(1 - s0))), ('alpha_s', '0.0146', 2*ALPHA), ('v', '247.62', vc),
        ('m_mu/m_e', '206.5870', (963/67)**2), ('m_tau (MeV)', '1793.22', (3969/67)**2*ME*1e3),
        ('m_u/m_d', '0.4557', u0[0]/d0[0]), ('m_s/m_ud', '27.207', 2*d0[1]/(u0[0] + d0[0])),
        ('m_s', '125.9', d0[1]*un), ('m_c/m_s', '11.784', u0[1]/d0[1]), ('m_b/m_s', '54.04', d0[2]/d0[1]),
        ('m_t', '404.1', u0[2]*un*1e-3), ('V_us', '0.22431', abs(V0[0, 1])), ('V_cb', '0.04186', abs(V0[1, 2])),
        ('V_ub', '0.003812', abs(V0[0, 2])), ('phi_3', '63.85', ph[2]), ('sin^2 theta_12', '0.3106', n0['s12']),
        ('sin^2 theta_13', '0.02114', n0['s13']), ('sin^2 theta_23', '0.4931', n0['s23']),
        ('delta', '265.6', n0['delta']),
        ("omega_b, the sphalerons' ideal share and nothing lost", '0.0274', O['ob']*(28/79)/LOST)]
for nm, pr, x in rows:
    row('whole-numbers', 'Table, count alone: ' + nm, pr, x)
q = by_color()
for k, pr in (('MZ', '91.17'), ('als', '0.1185'), ('G', '1.06'), ('v', '246.22'), ('MH', '125.1'),
              ('mu', '206.7683'), ('tau', '1777.00'), ('ud', '0.4550'), ('s_ud', '27.221'), ('ms', '91.9'),
              ('cs', '11.766'), ('bs', '54.06'), ('Mt', '171.2'), ('Vus', '0.22431'), ('Vcb', '0.04192'),
              ('Vub', '0.003819'), ('phi3', '63.86'), ('D21', '8.02'), ('D31', '2.67'), ('s12', '0.3093'),
              ('s13', '0.02257'), ('s23', '0.4884'), ('delta', '264.5'), ('ob', '0.0225'), ('oc', '0.116'),
              ('theta', '1.027'), ('As_', '2.134'), ('ns', '0.9724')):
    row('whole-numbers', 'Table, full: ' + k, pr, q[k])
row('whole-numbers', 'the splittings high at two orders (%)', '16', 100*(9.34/8.02 - 1))
row('whole-numbers', 'the top low at two orders (GeV)', '3', q['Mt'] - 168.3)
row('whole-numbers', 'the Higgs boson within (GeV)', '0.8', q['MH'] - 124.4, some=0.15)
row('whole-numbers', 'the top, two orders with low color given (GeV)', '1.5', q['Mt'] - 169.7)
row('whole-numbers', 'the Higgs boson (GeV)', '0.9', 126.0 - q['MH'])
row('agreement', "G from color, with the records' spacing", '0.39', q['G']/2.727)
for nm, pr, x in (("the records' spacing", '0.39', 1/2.727), ("a link's interval, 2.35 a", '0.45', 1/2.35),
                  ('a bit of 4 pi T', '13.4', 4*pi), ('a bit of pi T/3', '1.11', pi/3),
                  ('the strip between the directions of light', '0.60', exp(-0.5772156649))):
    row('size', "G from color with " + nm, pr, q['G']*x)
close()
