"""Secs. S18, charged leptons, and S19, neutrinos."""
from math import atan2, degrees, exp, log, pi, radians, sqrt, tan

import numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize_scalar

from top_runs import Q
from ledger import close, row
from ours import AL, base, C, chain, GEV, LNT, MA, MEV, our


p = base()
a = AL/pi
mu, sm = chain.MUON, 4.6e-6/206.7682827
ae = chain.ALPHA_EFF_MU
X = mu**2
row('muon-under-definition-def', '1/a_eff(m_mu)', '136.0787', 1/ae)
row('muon-under-definition-def', 'm_mu/m_e', '206.7682849', mu, within=1)
row('muon-under-definition-def', 'ppm', '0.011', (mu/206.7682827 - 1)*1e6, within=0.6)
row('muon-under-definition-def', 'errors', '0.5', (mu/206.7682827 - 1)/sm)
I = 2*quad(lambda z: z*(1 - z)*log(1 + z*(1 - z)*X), 0, 1, epsabs=1e-13)[0]
row('muon-under-definition-def', 'the integral', '1.124584', 3/8*I, within=2)
F = quad(lambda z: 1, 0, 1)[0]
pw = 2/3*(log(mu) - 5/6)*3/8*1
row('muon-under-definition-def', 'with whole pairs', '1.124566', (log(X)/3 - 5/9)*3/8, within=2)
d2 = 3/8*a + 3/8*I*a*a
own2 = (963/67)**2*exp(d2)
row('muon-under-definition-def', 'to that order, ppm', '-0.049', (own2/206.7682827 - 1)*1e6, within=1.5)
row('muon-under-definition-def', 'the loop beyond its logarithm', '-0.873', 0.251 - 1.1245, within=1)
row('muon-under-definition-def', 'ppm', '-4.76', (own2/206.7682827 - 1)*1e6 - 0.8736*a*a*1e6, within=6)
row('muon-under-definition-def', 'errors', '-211', (own2/206.7682827 - 1 - 0.8736*a*a)/sm, within=4)
row('muon-under-definition-def', 'by quantum electrodynamics, ppm', '0.187',
    (own2/206.7682827 - 1 + (0.917 + 0.251 - 1.1245)*a*a)*1e6, within=5)
row('muon-under-definition-def', 'errors', '8.4', (own2/206.7682827 - 1 + (0.917 + 0.251 - 1.1245)*a*a)/sm,
    within=3)
dm = 206.7682827/mu - 1
row('muon-under-definition-def', 'c', '-0.002', dm/(3/8*ae/pi*AL))
row('muon-under-definition-def', 'the second order that the ratio asks for', '1.1226', 1.124566 + dm/a/a,
    within=1)
row('muon-under-definition-def', 'its error', '0.0041', sm/a/a)
row('muon-under-definition-def', 'the place', '0.99', exp(dm/(a*a/4)))
row('muon-under-definition-def', 'its error', '0.02', sm/(a*a/4))
z = 3/8*ae/pi
row('muon-under-definition-def', 'added to the mass, errors low', '16.8', (z*z/2 - (mu/206.7682827 - 1))/sm)
row('muon-under-definition-def', 'in two halves', '8.2', (z*z/4 - (mu/206.7682827 - 1))/sm)
two = a*a*(0.5*log(mu) + chain.Z3 - 5/24)
row('polarization-coefficients', 'the two-loop term, ppm', '0.0174', 3/8*ae/pi*two/(1 - 0.007)*1e6, within=1.1)
row('polarization-coefficients', 'of zeta_3', '0.0057', 3/8*ae/pi*a*a*chain.Z3/(1 - 0.007)*1e6)
row('muon-remainders', 'rM of the top, 1e-17', '3', our('m_t')/MA*1e17, within=1)
row('sec:s-tau', 'MeV', '0.01', a*a*1777)
mt = p.m_tau
row('sec:s-tau', '1/alpha_e(m_tau)', '135.4787', 1/(AL/(1 - chain.electron_pairs(mt))), within=1)
row('sec:s-tau', 'one loop, 1e-2', '1.13365', AL/3/pi*(2*log(mt) - 5/3)*100, within=1)
row('sec:s-tau', 'two loops, 1e-5', '2.74', a*a*(0.5*log(mt) + chain.Z3 - 5/24)*1e5)
M = chain.tau(0)
by = lambda D: chain.by_kernel(D, M, (100, 500, 2000, 8000))
row('sec:s-tau', "the electron's pairs, 1e-5", '-8.62', by(lambda k: chain.spacelike(k, 1.0))*1e5, within=1)
row('sec:s-tau', "the muon's", '-1.35', by(lambda k: chain.spacelike(k, mu))*1e5)
row('sec:s-tau', "the tau's own", '-0.08', by(lambda k: chain.spacelike(k, M))*1e5)
row('sec:s-tau', 'the leptons alone, MeV', '1777.040', M*MEV, within=1)
m = mt*MEV
row('sec:s-tau', 'm_tau', '1776.997', m)
row('sec:s-tau', 'm_tau/m_e', '3477.497', mt)
row('sec:s-tau', 'PDG, errors', '0.7', (m - 1776.93)/0.09)
row('sec:s-tau', 'PDG, %', '0.0038', 100*(m/1776.93 - 1))
row('sec:s-tau', 'Belle II, errors', '-0.7', (m - 1777.09)/0.14)
row('sec:s-tau', 'Belle II, %', '-0.0052', 100*(m/1777.09 - 1))
row('sec:s-tau', 'CODATA, errors', '1.1', (m - 1776.86)/0.12)
row('sec:s-tau', 'CODATA, %', '0.0077', 100*(m/1776.86 - 1))
K = lambda e, u, t: (e + u + t)/(sqrt(e) + sqrt(u) + sqrt(t))**2 - 2/3
me = MEV
row('sec:s-tau', 'Koide, 1e-6', '1.58', K(1, mu, mt)*1e6, within=2)
row('sec:s-tau', 'without the hadrons', '4.01', K(1, mu, mt + 0.0430/me)*1e6, within=2)
row('sec:s-tau', 'slope', '56.5', (K(1, mu, mt + 1/me) - K(1, mu, mt))*1e6, within=2)
q = K(1, 206.7682827, 1776.93/me)*1e6
row('sec:s-tau', 'measured', '-2.2', q)
e = (K(1, mu, 1777.02/me) - K(1, mu, 1776.93/me))*1e6
row('sec:s-tau', 'its error', '5.1', e)
row('sec:s-tau', 'errors away', '0.7', (1.58 - q)/e)
row('sec:s-tau', '%', '172', 100*(1.58 + 2.2)/2.2)
row('charged-leptons', '(v/M_a)^2, 1e-33', '2', (our('v')/MA)**2*1e33, within=1)


# Sec. S19 (Neutrinos): the matrix with u, v, kappa, the closed state, and the phase free
def nu(L=26.64, kappa=0.10212, u=(0, 1, 1), v=(1, 1, 3), w=(1, 1, 0), closed=1/8, turn=120, sv=1, sw=1):
    u, v, w = (np.array(x, float) for x in (u, v, w))
    m_ = np.outer(u, u) + kappa*(sv*np.exp(1j*radians(turn))*np.outer(v, v) + sw*closed*np.outer(w, w))
    e, U = np.linalg.eigh(m_.conj().T@m_)
    e = np.sqrt(abs(e))
    U = U*np.exp(-0.5j*np.angle(np.diag(U.T@m_@U)))
    s13 = abs(U[0, 2])**2
    J = (U[0, 0]*U[1, 1]*np.conj(U[0, 1])*np.conj(U[1, 0])).imag
    s12, s23 = abs(U[0, 1])**2/(1 - s13), abs(U[1, 2])**2/(1 - s13)
    r = sqrt(max(s12*(1 - s12)*s23*(1 - s23)*s13, 1e-30))
    d = degrees(atan2(J/r/(1 - s13), (abs(U[1, 0])**2 - s12*(1 - s23) - (1 - s12)*s23*s13)/2/r))%360
    al = [2*degrees(np.angle(U[0, i]*np.conj(U[0, 0])))%360 for i in (1, 2)]
    m = L*e
    return dict(m=m, s12=s12, s13=s13, s23=s23, d=d, a21=al[0], a31=(al[1] + 2*d)%360,
                D21=(m[1]**2 - m[0]**2)*0.1, D31=(m[2]**2 - m[0]**2)*1e-3,
                ratio=(e[1]**2 - e[0]**2)/(e[2]**2 - e[0]**2), sum=sum(m), beta=sqrt(sum(abs(U[0])**2*m*m)),
                bb=abs(m_[0, 0])*L)


o = nu(p.lam_nu*MEV*1e9, p.kappa)
row('first-channel-gauge-invariance', 'u = (1,1,1), sin^2 theta_13', '0.34', nu(u=(1, 1, 1))['s13'])
row('neutrinos-scale', 'the other turn, delta', '96', nu(turn=-120)['d'])
row('neutrinos-scale', 'kappa dressed', '0.1021', 8/81/sqrt(2*p.at_Ma[2]))
w1 = nu(26.52)
row('neutrinos-matrix-act-calculus', 'm_1', '0.51', o['m'][0])
row('neutrinos-matrix-act-calculus', '9/8 kappa^2, by the determinant', '1.125',
    np.prod(o['m'])/(0.10212**2*26.64**3), within=6)
row('neutrinos-matrix-act-calculus', 'the ratio', '0.0300', o['ratio'])
row('neutrinos-matrix-act-calculus', 'delta', '264', o['d'])
row('neutrinos-matrix-act-calculus', 'alpha_21', '264', o['a21'])
row('neutrinos-matrix-act-calculus', 'alpha_31', '336', o['a31'])
x = nu(sv=-1)
row('neutral-contraction', 'the open ring with the other sign, sin^2 theta_13', '0.015', x['s13'],
    note='without the closed state %.4f'%nu(sv=-1, sw=0)['s13'])
row('neutrinos-own-routes', 'one measurement alone, ways', '219', 3*73)
row('neutrinos-own-routes', 'times too heavy', '10.7', (219/67)**2)
row('neutrinos-own-routes', "the muon network's own ways", '1.60', 107/67)
row('neutrinos-own-routes', "the tau network's", '2.19', 147/67)
row('neutrinos-own-routes', 'only the ways reached, m_mu/m_e', '185', (59*9/39)**2)
row('neutrinos-own-routes', 'v, GeV', '731', (46640/39)**2*GEV, note='the count')
row('operator-among-neutral-webs', 'the electron, %', '0.566', 100*(1 - 246.21965/chain.V_COUNT/GEV))
row('neutrinos-scale-dressing', 'a round of one tick', '0.83', 2*tan(pi/8))
row('neutrinos-scale-dressing', 'the scale then, meV', '32', 26.64/(2*tan(pi/8)))
row('neutrinos-scale-dressing', 'by pi/4', '34', 26.64/(pi/4))
row('neutrinos-scale-dressing', 'the docks with the phases +-pi/4', '15', 26.64/tan(np.arccos(np.cos(pi/4)/sqrt(2))))
D = 1/sqrt(2*p.at_Ma[2])
row('neutrinos-scale-dressing', 'no dressing, %', '7', 100*(D*D - 1))
row('neutrinos-scale-dressing', 'squared, %', '-6', 100*(1/D**2 - 1))
row('neutrinos-scale-dressing', 'the factor', '1.0339', D)
row('neutrinos-scale-dressing', 'amplitude, first', '0.730', sqrt(1 + 0)*D*D/sqrt(1 + D**4))
row('neutrinos-scale-dressing', 'second', '0.719', D/sqrt(1 + D*D))
row('neutrinos-scale-dressing', 'measured couplings', '1.03392',
    1/sqrt(2*(0.5 - 4*pi/104.689*3/16/LNT*(1 - 2*4*pi/48.952/8/pi**2))), within=1.2)
v2 = 246.59
Ln = lambda r, s2=p.at_Ma[2]: 67**2*2*s2*v2**2/MA*1e12*r
row('neutrinos-scale-dressing', 'the scale with r = 0.7614', '26.52', Ln(0.7614))
row('neutrinos-scale-dressing', 'with our own r', '26.64', p.lam_nu*MEV*1e9)
row('neutrinos-scale-dressing', 'its r', '0.7650', p.r_run*p.r_match, within=2)
for k, i, pr in (('m', 1, '8.66'), ('m', 2, '49.91')):
    row('neutrinos-scale-dressing', 'm_%d'%(i + 1), pr, w1[k][i])
for k, pr in (('sum', '59.08'), ('beta', '8.89'), ('bb', '2.56')):
    row('neutrinos-scale-dressing', k, pr, w1[k], within=1, note='from the rounded scale, 26.52')
for v_, pr in ((o['m'][1], '8.70'), (o['m'][2], '50.13'), (o['sum'], '59.34'), (o['beta'], '8.93'),
               (o['bb'], '2.57')):
    row('neutrinos-scale-dressing', 'at our own scale', pr, v_)
row('neutrinos-scale-dressing', "the first intermediate's energy", '1.067', D*D*26.52/26.57)
row('neutrinos-scale-dressing', 'above the splittings, %', '0.2', 100*(26.64/26.57 - 1), within=0.7)
row('neutrinos-scale-dressing', 'm_bb over kappa Lambda', '0.9437', o['bb']/(p.kappa*p.lam_nu*MEV*1e9),
    within=1, note='sqrt(57)/8')
row('neutrinos-scale-dressing', 'kappa^2 Lambda, meV', '0.277', 0.10212**2*26.52)
row('neutrinos-scale-dressing', '(67 x 8/81)^2 v^2 r/M_a', '0.277', (67*8/81)**2*v2**2/MA*1e12*0.7614,
    within=0.6)
row('neutrinos-scale-dressing', 'at our own masses', '0.278', 0.10212**2*26.64)
row('neutrinos-scale-dressing', 'errors', '0.9', (0.2766 - 0.272)/0.005)
row('neutrinos-scale-dressing', 'errors at our masses', '1.2', (0.2778 - 0.272)/0.005)
row('neutrinos-scale-dressing', '%', '2.2', 100*(0.278/0.272 - 1), within=0.6)
row('neutrinos-scale-dressing', 'm_beta^2 over m_bb^2', '12.105', (o['beta']/o['bb'])**2, within=30,
    note='230/19')
row('neutrinos-scale-dressing', 'the ratio at the measured angle', '0.0296', 0.0300*(0.0222/0.0226)**0.82,
    within=1.1)
y = [nu(kappa=0.10212*k) for k in (0.97, 1.03)]
row('neutrinos-scale-dressing', 'sin^2 theta_12, from', '0.308', min(t['s12'] for t in y))
row('neutrinos-scale-dressing', 'to', '0.310', max(t['s12'] for t in y))
row('neutrinos-scale-dressing', 'delta, from', '263', min(t['d'] for t in y))
row('neutrinos-scale-dressing', 'to', '266', max(t['d'] for t in y), within=1)
g = minimize_scalar(lambda L: ((nu(L, 8/81)['D31'] - our('dm31'))/0.0135)**2, bounds=(24, 29), method='bounded').x
row('neutrinos-scale-dressing', 'one dressing for both, D21', '7.10', nu(g, 8/81)['D21'], within=5)
row('neutrinos-scale-dressing', "the ring's weight", '0.10212', p.kappa)
row('neutrinos-scale-dressing', 'the second energy', '1.0339', D)
row('neutrinos-scale-dressing', 'per GeV of the top along the line, %', '1.05', 0.43 + 0.29*2.1, within=2)
row('neutrinos-scale-dressing', "the census's pair, D21 over the measured, %", '1.1',
    100*(o['D21']/C.DATA['D21'][2] - 1), within=1)
row('neutrinos-scale-dressing', 'D31, %', '0.1', 100*(o['D31']/C.DATA['D31'][2] - 1), within=1)


def ob(L, k=p.kappa, turn=120.0):
    chain.PHASE_SENSE = turn/120.0
    x = chain.neutrino_mixing(L/(MEV*1e9), k)
    chain.PHASE_SENSE = 1
    u = (MEV*1e6)**2
    return dict(s12=x['s12'], s13=x['s13'], s23=x['s23'], delta=x['delta'], D21=x['D21']*u*1e5,
                D31=x['D31']*u*1e3)


# Bari's table as the program's parabola, good near our point
ch = lambda *z: C.quad_nu(ob(*z))[0]
best = lambda *z: minimize_scalar(lambda L: ch(L, *z), bounds=(26, 27.2), method='bounded')
L0 = p.lam_nu*MEV*1e9


def err(f, x, h):
    return 1/sqrt((f(x + h) + f(x - h) - 2*f(x))/2/h/h)


row('neutrinos-scale-dressing', 'chi^2 at our own scale', '6.3', ch(L0))
r = best()
row('neutrinos-scale', 'the scale that the six select', '26.57', r.x)
row('neutrinos-scale', 'its chi^2', '5.3', r.fun)
r = minimize_scalar(lambda k: best(k).fun, bounds=(0.099, 0.105), method='bounded')
e = err(lambda k: best(k).fun, r.x, 0.0005)
row('neutrinos-scale-dressing', "the ring's weight, the best", '0.1013', r.x, within=1.5)
row('neutrinos-scale-dressing', '2 sigma from', '0.1002', r.x - 2*e, within=1)
row('neutrinos-scale-dressing', '2 sigma to', '0.1025', r.x + 2*e, within=1)
f = lambda s: ch(L0*s/p.at_Ma[2], 8/81/sqrt(2*s))
r = minimize_scalar(f, bounds=(0.45, 0.49), method='bounded')
row('neutrinos-scale-dressing', 'sin^2 at M_a from the neutrinos', '0.4670', r.x, within=2)
row('neutrinos-scale-dressing', 'its error', '0.0014', err(f, r.x, 0.001), within=1.2)
f = lambda t: best(p.kappa, t).fun
r = minimize_scalar(f, bounds=(116, 124), method='bounded')
row('phases', "the turn of the neutrinos' ring", '119.7', r.x, within=1.6)
row('phases', 'its error', '0.4', err(f, r.x, 0.4), within=0.6)
D = C.DATA
row('neutrinos-scale-dressing', 'through the measured m_b: D21, errors', '1.8',
    (Q['mb']['D21'] - D['D21'][2])/D['D21'][3])
row('neutrinos-scale-dressing', 'D31, errors', '1.6', (Q['mb']['D31'] - D['D31'][2])/D['D31'][3])
row('neutrinos-scale-dressing', 'D21, %', '1.8', 100*(Q['mb']['D21']/D['D21'][2] - 1))
row('neutrinos-scale-dressing', 'D31, %', '0.8', 100*(Q['mb']['D31']/D['D31'][2] - 1))
row('neutrinos-scale-dressing', 'the scale above the selected, %', '0.6',
    100*(sqrt(Q['mb']['D31']/our('dm31'))*L0/26.573 - 1))
row('neutrinos-scale-dressing', "the census's pair: D21, errors", '1.1', (our('dm21') - D['D21'][2])/D['D21'][3])
row('neutrinos-scale-dressing', 'D31, errors', '0.3', (our('dm31') - D['D31'][2])/D['D31'][3])
close()
