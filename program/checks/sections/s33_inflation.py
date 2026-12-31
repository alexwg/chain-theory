"""Sec. S33, Inflation: the plateau and its alternatives, the end of inflation, the heat, and when the
perturbations are known.
"""
import math

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

from ours import AL, chain, CLOSED, DENSITY, GEV, HBAR, LNT, MEEV, our, OWN
from ledger import close, row
from plateau import AS0, JEND, KT, MPR, NS0, roll, theta, tilt
from roll import Any, power


pi, ln = math.pi, math.log
# Planck 2018, ln(10^10 A_s) = 3.044(14)
A18, E18 = math.exp(3.044)/10, math.exp(3.044)/10*0.014
# the latest joint fit
AJ, EJ = 2.1115, 0.0232
r = roll()
sp = r.s
V0 = 3*r.H0**2
mu = r.H0*math.sqrt(JEND)/pi
Nz = r.N1
yz = sp.sol(Nz)
he = CLOSED['H_end']/MPR
hs = he*1.0479
NS = 54.43
S0 = 8*pi**2/r.H0**2
row('primordial-perturbations', 'coasting, share of the amplitude', '0.15%', 1/12/NS)
o = {p: power(p).out() for p in (1, 2, 3, 4)}
for p, t in ((1, '0.25'), (3, '10')):
    row('primordial-perturbations', f'A_s if V0-V falls as the power {p}', t, o[p][0])
sl = (power(2.01).out()[0] - power(1.99).out()[0])/0.02
row('primordial-perturbations', 'power that the measured A_s asks for', '1.994', 2 + (AJ - AS0)/sl)
row('primordial-perturbations', 'its error', '0.006', EJ/sl)
row('primordial-perturbations', 'two units together, A_s', '33', o[4][0])
row('primordial-perturbations', 'the same, n_s', '0.969', o[4][1])
N = np.linspace(Nz - 0.02, Nz, 40001)
y = sp.sol(N)
i0 = int(np.argmax(0.5*y[1]**2 >= 1))
row('primordial-perturbations', 'the same on the run', '2.64', (y[0, i0]/mu)**2)
row('primordial-perturbations', 'V there', '0.62', 1 - (mu/y[0, i0])**2)
row('primordial-perturbations', 'half the units at the zero', '2.98', tilt(0.5)[0])
row('primordial-perturbations', 'mass inside a spread source, H', '84', math.sqrt(3)*r.H0/hs/mu, within=1)


def shell(a):
    m, s = (1 + a)/2, 4/(a - 1)
    return (lambda x: s/8*(x*x - 1)**2/x/x if x*x < a else 1 - m/x/x,
            lambda x: s/4*(x - x**(-3)) if x*x < a else 2*m*x**(-3))


b = Any(*shell(1.16), xe=1.0001).out()[0]
row('primordial-perturbations', 'source out to 1.16, sigma', '-2', (b - AJ)/EJ, within=0.6)
row('primordial-perturbations', 'the same, percent', '-2%', b/AJ - 1, within=0.6)
row('primordial-perturbations', 'source out to twice', '1.77', Any(*shell(2.0), xe=1.0001).out()[0])
for p, q, u, w in ((1, '4/3', '+2.5', '+1.5'), (3, '8/5', '+1.3', '+0.1'), (4, '5/3', '+1.0', '-0.3'),
                   (2, '3/2', '+1.8', '+0.6')):
    row('primordial-perturbations', f"n_s for q={q}, Planck 2018's error", u, (o[p][1] - 0.9649)/0.0042)
    row('primordial-perturbations', 'the same, latest fit', w, (o[p][1] - 0.9702)/0.0035)
row('primordial-perturbations', 'root of V harmonic', '1.54',
    Any(lambda x: (1 - x**(-2))**2, lambda x: 4*(1 - x**(-2))*x**(-3), xe=1.00001).out()[0])
row('primordial-perturbations', 'square of V harmonic', '2.97',
    Any(lambda x: math.sqrt(max(1 - x**(-2), 0)), lambda x: x**(-3)/math.sqrt(max(1 - x**(-2), 1e-14)),
        xe=1.0000001).out()[0])
Tr = CLOSED['T_end']*OWN['Ma']*GEV
row('primordial-perturbations', 'e-folds from the pivot to the end', '54.43', o[2][3])
row('primordial-perturbations', 'reheating, 10^15 GeV', '1.21', Tr/1e15)
row('primordial-perturbations', 'H at the pivot over the end', '1.048', o[2][2])
row('primordial-perturbations', 'n_s', '0.9724', o[2][1])
row('primordial-perturbations', 'n_s, leading', '0.97244', 1 - 1.5/NS)
g, g0 = 105.17, 3.930
row('primordial-perturbations', 'first term of the e-folds', '54.38',
    ln((g0/g)**(1/3)*(pi**2*g/90)**0.25*math.sqrt(he)/KT))
row('primordial-perturbations', 'second term', '0.05', ln(o[2][2]))
p1 = math.sqrt(2/math.sqrt(6)*mu)
row('primordial-perturbations', 'the same by the free fall', '0.05', math.sqrt(6)/2*mu*ln(p1/mu))
row('primordial-perturbations', 'units at the zero', '5.40e9', JEND)
row('primordial-perturbations', "the plateau's own H over the pivot's", '0.05%', r.H0/he/o[2][2] - 1)
row('primordial-perturbations', "with the H of the end", '2.23', power(2, muH=he/r.H0).out()[0])
for k, t, w in ((0.25, '4.18', 'units in fours'), (ln(2), '2.55', 'counted with one half'),
                (2.0, '1.53', 'spread at the exit; two e-folds'), (3.0, '1.26', 'three e-folds'),
                (0.5, '2.98', 'an e-fold of area'), (100.0, '0.27', 'a hundred relics'),
                (ln(2)/pi, '4.44', 'units of the coupling G m^2')):
    row('primordial-perturbations', f'A_s, {w}', t, tilt(k)[0])
Nh = 4*pi/CLOSED['H_end']**2/(4*pi/CLOSED['relic']**2)
row('primordial-perturbations', "horizon's bits over the relic's sphere", '23', Nh)
row('primordial-perturbations', 'A_s, no mass recorded', '0.50', tilt(Nh)[0])
k = 20.0
for _ in range(10):
    k = Nh/tilt(k)[2]['H']**2
row('primordial-perturbations', "A_s, the plateau's own horizon", '0.56', tilt(k)[0])
ql = -ln(tilt(1.1)[0]/tilt(1/1.1)[0])/ln(1.21)*2
for s_, t in ((1, '1.000'), (-1, '1.023')):
    row('primordial-perturbations', 'radius of the sphere by A_s, 1 sigma', t, ((AJ + s_*EJ)/AS0)**(-1/ql),
        note='A_s goes as the radius to -%.3f'%ql)
row('primordial-perturbations', 'chance that a relic holds a quantum, by A_s, over ours', '0.98', (AJ/AS0)**(2/ql))
row('primordial-perturbations', 'its error', '0.02', EJ/AS0*2/ql)
row('primordial-perturbations', 'where the formula is taken, e-folds before k = aH', '0.73', 2 - np.euler_gamma - ln(2))
row('primordial-perturbations', "bits of a black hole as heavy as a relic", '1e-11', pi/LNT**2*CLOSED['relic']**2)
row('primordial-perturbations', 'spheres side by side', '100', (CLOSED['relic']/CLOSED['H_end'])**3, within=12)
Le = ln(math.sqrt(4*pi)*OWN['Ma']/67)
row('primordial-perturbations', "path on the electron's own sphere", '48', Le)
row('primordial-perturbations', 'crossed with', '0.35', AL*Le)
row('primordial-perturbations', 'Lambda with a mass recorded, power of ten', '41.8', 2*Le/ln(10))
x0 = math.atanh(CLOSED['H_end']/CLOSED['relic'])


def black(l, w=1.0):
    """share of a wave with the momentum l and the frequency w that a black sphere takes in, de Sitter space"""
    f = lambda x, y: [y[1], (l*(l + 1)/math.sinh(x)**2 - 2/math.cosh(x)**2 - w*w)*y[0]]
    s = solve_ivp(f, (x0, 16), [1.0 + 0j, -1j*w], rtol=1e-10, atol=1e-12)
    u, v = s.y[:, -1]
    i = (u + 1j*v/w)/2
    return 1/abs(i)**2


for l, t in ((0, '0.90'), (1, '0.04'), (2, '2e-4')):
    row('primordial-perturbations', f'taken by a black sphere, l={l}', t, black(l), within=0.6)
row('primordial-perturbations', 'zero on a horizon, M_a', '1.13', math.sqrt(4/pi))
row('primordial-perturbations', 'one unit, A_s too high by', '7e4', math.sqrt(JEND))
row('primordial-perturbations', 'zero out of reach, units', '3e14', pi/4*1.54**2*1.48e14)
row('primordial-perturbations', 'number times coupling at the zero', '1e-4', JEND*CLOSED['H_end']**2/4/LNT,
    within=0.6)
lead = 4*o[2][3]**1.5/math.sqrt(S0*JEND)*1e9
row('primordial-perturbations', 'factor of the exact modes', '0.988', AS0/lead, within=0.6)
row('primordial-perturbations', 'lowered by, percent', '0.8%', 1 - AS0/0.996/lead, within=0.6)
tau = 0.5*ln(AS0/1.8781)
row('primordial-perturbations', 'tau', '0.064', tau)
row('primordial-perturbations', 'tau, sigma', '0.9', (tau - 0.0587)/0.0058)
row('primordial-perturbations', 'tau, percent', '9%', tau/0.0587 - 1)
yp = sp.sol(Nz - o[2][3])
Hp = math.exp(yp[2])
row('primordial-perturbations', 'frees at the pivot, H', '0.0029', 1/2/pi/NS)
dS = 2e9/lead
row('primordial-perturbations', 'counts above the zero, over it, down to which a quantum fits', '3e-5',
    (2*math.sqrt(JEND) + 1)/JEND)
row('relic-sphere', 'chance to miss at the whole count below the zero', '6e-11', 1 - math.floor(JEND)/JEND)
row('relic-sphere', 'a quantum found at the zero, if all places counted alike', '0.63', 1 - (1 - 1/1296)**1296)
row('primordial-perturbations', 'standard deviations of a perturbation of 0.7', '15000',
    0.7/math.sqrt(AS0*1e-9), some=0.02)
row('primordial-perturbations', 'speed of sound that the measured A_s asks for', '1.01', AS0/AJ)
row('primordial-perturbations', 'its error', '0.01', EJ/AJ, unit=0.01)
row('primordial-perturbations', 'mass along the roll, H^2', '-0.041', -18/8/NS)
row('primordial-perturbations', 'nats that the horizon gains in an e-fold', '9.3e8', dS,
    note='slow roll, 2/A_s; the exact roll gives %.3g'%(8*pi**2/Hp**2*yp[1]**2))
row('primordial-perturbations', 'their spread', '4.3e4', math.sqrt(2*dS),
    note='exact roll %.3g'%math.sqrt(2*8*pi**2/Hp**2*yp[1]**2))
row('primordial-perturbations', 'the size 2/S, too small', '1e5',
    AS0*1e-9/(2/(4*pi/CLOSED['H_end']**2*LNT/o[2][2]**2)), within=0.6)
nats = S0*JEND/math.sqrt(S0*JEND*NS)  # S - S_0 = S_0 j_end/j, with j^2 = S_0 j_end N_*
row('primordial-perturbations', 'nats from the far plateau to the pivot', '1e11', nats)
row('primordial-perturbations', 'change of dS/dN in one nat, of itself', '3e-11', 3/nats)
row('primordial-perturbations', 'record 0.73 e-folds earlier', '2%', 1.5*0.73/NS)
row('primordial-perturbations', 'mass across the roll, H^2', '0.014', 6/8/NS)
row('primordial-perturbations', 'non-Gaussianity', '0.011', 5/8/NS)
row('primordial-perturbations', 'the same by the tilt', '0.011', 5*(1 - NS0)/12)
x = (4*pi/r.H0**2/JEND)**0.25
row('primordial-perturbations', 'a unit frees H, e-folds before the end', '0.16', x**4*mu**2/8)
# the end
H = lambda n: math.exp(sp.sol(n)[2])
Ns = N[i0]
row('condensation-end', "bits of the plateau's horizon", '1.5e14', 4*pi/(he*o[2][2]*MPR)**2)
row('condensation-end', 'in motion at the pivot', '0.15%', 1/12/NS)
row('condensation-end', 'in motion at the stop', '82%', H(Ns)**2/(V0*(mu/y[0, i0])**2))
row('condensation-end', 'in motion at the zero', '91%', H(Nz)**2*3/V0)
row('condensation-end', 'heat kept, in H', '23', (30/pi**2/g*abs(V0*2*mu**2/yp[0]**3*yp[1])/4)**0.25/Hp)
row('condensation-end', 'from the stop to the zero', '0.0071', Nz - Ns)
row('condensation-end', 'to the heat', '9e-4', math.sqrt(he))
row('condensation-end', 'A_s before the 0.4%', '2.142', power(2).out(False)[0])
for j_, t in ((0, '2.116'),):
    row('condensation-end', 'A_s, end at the stop', t, power(2, eps1=True).out(False)[0])
row('condensation-end', 'A_s, end 0.005 later', '2.131', power(2, eps1=True, back=-0.0049).out(False)[0],
    within=2)
E0 = 4*pi*(MPR*OWN['Ma']*GEV)**2/(CLOSED['H_end']*OWN['Ma']*GEV)
u_ = 2.6369*JEND
row('condensation-end', 'energy of a Hubble volume, GeV', '3.7e25', E0)
row('condensation-end', 'units at the stop', '1.4e10', u_)
row('condensation-end', 'for each, H_e', '1.3e3', E0/u_/(CLOSED['H_end']*OWN['Ma']*GEV))
nq = 1.2020569*(28 + 0.75*90)/pi**2*(Tr/(CLOSED['H_end']*OWN['Ma']*GEV))**3*4*pi/3
row('condensation-end', 'quanta of the plasma', '1.0e10', nq)
row('condensation-end', 'each at so many temperatures', '3', E0/nq/Tr)
row('condensation-end', 'quanta of motion for each of the plasma', '400', 700*JEND/nq, within=30)
Lam = CLOSED['G_Lambda']*4*LNT*OWN['Ma']**0/3
row('condensation-end', "Lambda's share of the plateau", '3e-109', Lam/(CLOSED['H_end']*o[2][2])**2)
d1 = theta(b=math.exp(-0.001), c=math.exp(-0.001)) - theta()
sth = -d1*1e3
sf = lambda w, d: 0.75*(1 - 3*w)*d
ob, eb = DENSITY['ob'], 0.000095
row('condensation-end', '100 theta falls by, for each s', '0.10', sth)
row('condensation-end', '0.01 as matter, densities', '0.7%', 1 - math.exp(-sf(0, 0.01)))
row('condensation-end', "the same, the angle in Planck 2018's errors", '2.5', sth*sf(0, 0.01)/0.00031)
row('condensation-end', '0.1 as matter, omega_b, sigma', '17', ob*(1 - math.exp(-sf(0, 0.1)))/eb,
    note="11 by Planck 2018's 0.00015; the same section's 6.6 and 1.7 take today's 0.000095")
row('condensation-end', '0.1, vacuum to radiation, sigma', '33', ob*(1 - math.exp(-0.75*2*0.1))/eb,
    note='the same')
Rr = np.array([[1, -0.5259, 0.3882], [-0.5259, 1, -0.3432], [0.3882, -0.3432, 1]])
U = np.diag([7.98e-5, 3.6e-5, 1.96e-4])**2
ours = np.array([DENSITY['ob'], DENSITY['oc'], our('theta_MC')])
D = np.array([-DENSITY['ob'], -DENSITY['oc'], -sth])
L = 0.75*math.sqrt(he)


def fit(m, e, own):
    V = np.linalg.inv(Rr*np.outer(e, e) + own*U)
    return D@V@(np.array(m) - ours)/(D@V@D) - L, 1/math.sqrt(D@V@D)


s18 = fit((0.02241, 0.1200, 1.04083), (0.00015, 0.0012, 0.00031), 1)
row('condensation-end', "s by Planck's three values", '-0.0052', s18[0], within=5,
    note='our own errors taken without their ties')
row('condensation-end', 'its error', '0.0025', s18[1], within=3)
row('condensation-end', 'as matter', '0.0035', 0.0026/0.75)
row('condensation-end', 'motion allowed', '0.004', -s18[0]/1.5, within=0.6)
row('condensation-end', 'left by the least time', '4.6e-4', math.sqrt(he)/2)
sj = fit((0.022485, 0.1193, 1.04066), (0.000095, 0.0010, 0.00024), 0)
row('condensation-end', 'motion that the data would like, 10^-3', '2.6', -sj[0]/1.5*1e3)
row('condensation-end', 'its error', '1.2', sj[1]/1.5*1e3)
row('condensation-end', 'the angle at a sudden end, sigma', '-3.0', (our('theta_MC') - sth*L - 1.04066)/0.00024)
row('condensation-end', 'densities higher by', '0.07%', L)
w = y[1]**2/3 - 1
S = np.concatenate([[0], np.cumsum(0.75*(1 - 1.5*(w[1:] + w[:-1])))*(N[1] - N[0])])
S -= S[i0]
row('condensation-end', "the angle, heat at the worst moment, Planck 2018's errors", '-4.2',
    (our('theta_MC') - sth*S[i0:].max() - 1.04083)/0.00031)
row('condensation-end', 'densities, lowest', '-0.35%', math.exp(-(S[-1] - S[i0:]).max()) - 1)
row('condensation-end', 'densities, highest', '0.12%', -(S[-1] - S[i0:]).min())
row('condensation-end', 'the last 0.004', '0.13%', -(S[-1] - S[N >= Nz - 0.004]).min(), within=1)
row('condensation-end', 'plateau lower at most', '2.4%', 1 - (he/H(Ns))**2, within=0.6)
row('condensation-end', "A_s, closings and heat at the stop, Planck 2018's errors", '0.6',
    (power(2, eps1=True).out(False)[0] - A18)/E18)
row('condensation-end', 'at the zero', '1.5', (2.14233 - A18)/E18)


def wait(d):
    """A_s if the energy waits d e-folds as matter after the zero, the closings at the end of the wait"""
    q = power(2)
    q.He *= math.exp(1.5*d)
    q.H0 = brentq(lambda h: q.background(h) - q.He, q.He, 1.2*q.He, xtol=1e-15, rtol=1e-7)
    q.background(q.H0)
    q.T *= math.exp(d)
    return q.out()[0]


row('condensation-end', "a wait as matter, two of Planck's errors", '0.007',
    brentq(lambda d: wait(d) - A18 - 2*E18, 0, 0.02, xtol=2e-4), note='with the 0.4% taken off')
row('condensation-end', 'relics, share of the energy', '5e-25',
    24*math.exp(-CLOSED['relic_entropy'])*CLOSED['relic']*OWN['Ma']*GEV/E0)
for n, a, b_, c_, d_ in ((4, '3.6%', '0.11', '2.8%', '6.6'), (1, '0.9%', '0.03', '0.7%', '1.7')):
    f = n/(106.75 + n)
    row('condensation-end', f'{n} more kinds, share', a, f)
    row('condensation-end', 'in N_eff', b_, n*4/7*(43/4/106.75)**(4/3))
    q = (1 - f)**(-0.75) - 1
    row('condensation-end', 'densities', c_, q)
    row('condensation-end', 'omega_b, sigma', d_, ob*q/eb)
row('condensation-end', 'a unit near the zero, H_e', '3600', 4*pi*(V0/3)/he**4/JEND, within=60)
row('condensation-end', 'three quanta to a closing', '4e-9', 36/nq)
m = math.sqrt(6*V0)/mu/he
row('condensation-end', 'curvature at the zero, H_e', '216', m)
row('condensation-end', 'decay by gravity, a hundred kinds', '3e-5', 100*m**3*he**2/8/pi)


def sym(n):
    """bits severed through the middle of n qubits a side, every joining added alike"""
    from scipy.special import comb
    h = n//2
    c = lambda a, M: math.sqrt(comb(h, a)*comb(h, M - a)/comb(n, M)) if 0 <= M - a <= h else 0.0
    P = np.zeros(((h + 1)**2, (h + 1)**2))
    for M in range(n + 1):
        for a in range(h + 1):
            for b in range(h + 1):
                if 0 <= M - a <= h and 0 <= M - b <= h:
                    P[a*(h + 1) + b, (M - a)*(h + 1) + M - b] += c(a, M)*c(b, M)/math.sqrt(n + 1)
    q = np.linalg.svd(P, compute_uv=False)**2
    q = q[q > 1e-15]
    return -(q*np.log2(q)).sum()


row('condensation-end', 'bits through the middle of 32', '4.50', sym(32))
row('condensation-end', 'a final horizon', '1.2e3', 2*1.5*CLOSED['log2_Nt'])
x_ = brentq(lambda n: 4*pi/H(n)**2/JEND*(r.H0/H(n))**2*(mu/sp.sol(n)[0])**4 - 1, Nz - 2, Nz - 0.05)
row('condensation-end', 'units free less than H until, before the stop', '0.4', Ns - x_)
row('condensation-end', 'least time, e-folds', '9.2e-4', math.sqrt(he))
row('condensation-end', 'densities at 0.017 e-folds', '1.3%', 0.75*0.017)
row('condensation-end', 'energy of the ball, H_e', '1.7e3', pi/2/math.sqrt(he))
row('condensation-end', '1/T over E', '0.6', 2/pi)
row('condensation-end', 'a cycle of the heat, e-folds', '3.5e-3', 2*pi/3/(Tr/(CLOSED['H_end']*OWN['Ma']*GEV)))
row('condensation-end', 'way of the motion', '0.1', math.sqrt(6*he)/mu, within=0.6)
for bk, hh, a, u, v in ((None, '1.048', '2.142', '+1.5', '+2.1%'), (0.0, '1.035', '2.116', '+0.6', '+0.8%'),
                        (0.1, '1.013', '2.076', '-0.8', '-1.1%'), (0.5, '1.006', '2.082', '-0.6', '-0.8%'),
                        (1.0, '1.004', '2.106', '+0.3', '+0.4%'), (1.9, '1.002', '2.155', '+1.9', '+2.7%'),
                        (3.0, '1.002', '2.217', '+4.0', '+5.6%')):
    q = (power(2) if bk is None else power(2, eps1=True, back=bk)).out(False)
    nm = 'the zero' if bk is None else f'{bk} before the stop'
    row('condensation-end', f'{nm}: H ratio', hh, q[2])
    row('condensation-end', f'{nm}: A_s', a, q[0])
    row('condensation-end', f'{nm}: sigma', u, (q[0] - A18)/E18)
    row('condensation-end', f'{nm}: percent', v, q[0]/A18 - 1)
row('condensation-end', 'units leaving: sigma', '-0.6', (2.081 - A18)/E18)
row('condensation-end', 'units leaving: percent', '-0.9%', 2.081/A18 - 1)
row('condensation-end', 'tilt moves by at most', '0.0014', q[1] - NS0)
# freeze-out
n_ = np.linspace(Nz - 12, Nz, 200001)
h_ = np.exp(sp.sol(n_)[2])*MPR
lw = 3*(n_ - Nz) + np.log(h_) - 2*pi*CLOSED['relic']/h_
w_ = np.exp(lw - lw[-1])
cs = np.cumsum(w_)
row('condensation-end', 'greatest before the end', '0.07', Nz - n_[np.argmax(w_)])
row('condensation-end', 'half of them in the last', '0.28', Nz - n_[np.argmax(cs >= 0.5*cs[-1])])
row('condensation-end', 'nine tenths in the last', '0.84', Nz - n_[np.argmax(cs >= 0.1*cs[-1])])
# new volumes up to the stop
up = n_ <= Ns
t_ = [np.trapezoid(w_, n_), w_.max(), np.trapezoid((w_*np.gradient(3*n_ + 3*np.log(h_), n_))[up], n_[up])]
for a, t, dh, db in zip(t_, ('1.01', '2.05', '2.84'), ('-0.03%', '-2.5%', '-3.6%'),
                        ('-0.04%', '-3.7%', '-5.3%')):
    z = brentq(lambda q: math.log(a) - 2*math.log(q) + CLOSED['relic_entropy']*(1 - 1/q), 0.9, 1.01)
    row('condensation-end', f'count {t}', t, a)
    row('condensation-end', 'H_e moves by', dh, z - 1)
    row('condensation-end', 'omega_b moves by', db, z**1.5 - 1, within=0.6)
d_ = CLOSED['relic_entropy']
row('condensation-end', 'sum at the stop', '1.4', math.exp(d_*(1 - he/H(Ns)))*(he/H(Ns))**2)
row('condensation-end', 'on the plateau', '3.7', math.exp(d_*(1 - he/r.H0))*(he/r.H0)**2)
row('condensation-end', 'energy of the last stage, M_a', '5e6', 4*pi*MPR**2/CLOSED['H_end'])
row('condensation-end', 'units that go', '9e9', 1.6369*JEND)
row('condensation-end', 'in bit lengths', '2.5e4', (Nz - Ns)/CLOSED['H_end'], within=0.6)
row('condensation-end', 'swaps', '3300', math.sqrt(1/(CLOSED['H_end']*MPR)), within=20)
row('condensation-end', 'entropy, closings at the stop', '0.35%', S[-1], within=0.6)
# the motion turned back
Vp = lambda p: V0*(1 - (mu/p)**2) if abs(p) > mu else 0.0
dV = lambda p: 2*V0*mu*mu/p**3 if abs(p) > mu else 0.0


def go(y0, ev, T):
    f = lambda N, y: [y[1], -(3 - 0.5*y[1]**2)*y[1] - dV(y[0])*math.exp(-2*y[2]), -0.5*y[1]**2]
    ev.terminal = True
    return solve_ivp(f, (0, T), y0, events=ev, rtol=1e-10, atol=1e-14, max_step=2e-3, dense_output=True,
                     method='DOP853')


q, tot = [mu*(1 + 1e-9), -yz[1], yz[2]], 0.0
for n, d__, a in ((1, '25%', '2.22'), (2, '36%', '2.29'), (3, '44%', '2.35')):
    ev = lambda N, z: z[0] - mu*(1 + 1e-10) if N > 1e-4 else 1.0
    ev.direction = -1
    s = go(q, ev, 1.0)
    z = s.y[:, -1]
    tot += s.t[-1]
    k = math.exp(z[2] - yz[2])
    if n == 1:
        row('condensation-end', 'climbs to', '2.8', max(s.y[0])/mu)
        row('condensation-end', 'back after', '0.12', s.t[-1])
        row('condensation-end', 'energy left', '0.92', k*k)
    row('condensation-end', f'densities lower, {n} returns', d__, 1 - 1/(k**1.5*math.exp(3*tot)))
    row('condensation-end', f'A_s, {n} returns, the closings at the heat', a, AS0/k, within=1.1)
    q = [mu*(1 + 1e-9), -z[1], z[2]]
s = go([mu*(1 - 1e-12), yz[1], yz[2]], lambda N, z: 1.0, 0.2)
g_ = np.linspace(0, 0.2, 20001)
z = s.sol(g_)
st = Nz - Ns
k0 = int(np.argmax(z[0] <= 0))
row('condensation-end', 'count zero after the stop', '0.015', g_[k0] + st, within=0.6)
row('condensation-end', 'climbs to', '2.2', abs(z[0]).max()/mu)
row('condensation-end', 'count after 0.05', '4.9', np.interp(0.05, g_, (z[0]/mu)**2))


# recorded at the end alone: the field on an unperturbed metric
def late():
    lnk = ln(KT*r.T*(chain.P.g_entropy/chain.P.g_today)**(1/3))
    X = lambda n: lnk - (n - Nz + sp.sol(n)[2])
    Ni = brentq(lambda n: X(n) - 5.0, 0, Nz - 1)
    u0 = sp.sol(Ni)
    m2 = lambda p: -6*V0*mu*mu/p**4
    def f(n, y):
        p, u, lh = sp.sol(n)
        e = 0.5*u*u
        c = math.exp(2*X(n)) + m2(p)*math.exp(-2*lh)
        return [y[2], y[3], -(3 - e)*y[2] - c*y[0], -(3 - e)*y[3] - c*y[1]]
    a, h, k = math.exp(Ni - Nz), math.exp(u0[2]), math.exp(lnk)
    F = 1/math.sqrt(2*k)/a
    s = solve_ivp(f, (Ni, Nz - 1e-9), [F, 0, -F, -F*k/a/h], rtol=1e-8, atol=F*1e-13, method='DOP853')
    p, u, lh = sp.sol(Nz - 1e-9)
    return k**3/2/pi**2*(s.y[0, -1]**2 + s.y[1, -1]**2)/u**2*1e9


A_ = late()
row('perturbations-recorded', 'A_s if recorded at the end alone', '1.92', A_, within=2)
row('perturbations-recorded', 'lower by', '10%', 1 - A_/2.14233)
row('perturbations-recorded', 'cone after one e-fold', '0.63', 1 - math.exp(-1))
row('perturbations-recorded', 'after three', '0.95', 1 - math.exp(-3))
row('perturbations-recorded', 'one unit more, of the plateau', '2e-10', 1/JEND)
row('perturbations-recorded', 'units at the zero size later, over j_end', '1.1', (r.H0/he)**2)
row('perturbations-recorded', 'today, power of ten', '108',
    2*math.log10(CLOSED['H_end']*OWN['Ma']*MEEV*o[2][2]/(HBAR*67.3e3/3.0857e22)), within=0.6)
row('perturbations-recorded', 'spread at the bit scale, mu', '16', 1/math.sqrt(8*pi**2)/MPR*1/mu, within=0.6)
row('no-tensors', 'tensors of a quantized metric', '7.3e-5', 2*(he*o[2][2])**2/pi**2/(AS0*1e-9))
close()
