"""Sec. S35 Baryogenesis and S36 Nucleosynthesis: the units of B - L, what the scattering leaves of them, their
alternatives, and the light elements.
"""
from math import exp, hypot, log, pi, sqrt

import numpy as np
from scipy.integrate import quad

from ledger import close, row
from ours import chain, our, ours, World
from theory import asymmetry


w = World()
c, C, P, sky, D = w.chain, w.C, w.P, w.sky, w.C.DATA
E = w.END
GEV = w.GEV
Z3 = c.Z3
H0 = 100*w.look['h']
cH0 = 299792.458/H0
ob, eb = D['ob'][2], D['ob'][3]
f = P.f_BL
n = 12*f
# the photons of today's Hubble volume, and the signs drawn at random
T_K = 2.7255
ng = 2*Z3/pi**2*(T_K*8.617333262e-14/w.HBARC)**3
N = ng*4*pi/3*(cH0*w.MPC)**3
row('beginning-without-inflation', 'photons of the Hubble volume', '4.5e87', N)
row('beginning-without-inflation', 'their N^(-1/2)', '1.5e-44', N**(-0.5))
row('beginning-without-inflation', 'the same over ours', '2e-35', N**(-0.5)/sky.eta)
units = N*sky.eta/P.c_sph/f
row('least-flux-beginning', 'units in the Hubble volume', '1e79', units, some=0.1)
row('least-flux-beginning', 'the excess if each closing drew its sign, over ours', '3e-40', units**(-0.5))
rip = C.perturbations()
Ns = rip['N'] if isinstance(rip, dict) and 'N' in rip else rip.N
row('beginning-without-inflation', 'exponent of what thins the first network, 3 N_*', '163', 3*Ns)
# what is left of a unit on u_R d_R d_R, on QQd_R, and on an antilepton; weights 27, 27, 3
q1, q2, l = chain.left_of_each(ours().s, E['T']).values()
row('beginning-without-inflation', 'units if all were u_R d_R d_R', '11.44', 12*q1)
row('beginning-without-inflation', 'units if all were QQd_R', '10.46', 12*q2)
row('beginning-without-inflation', 'units if all were antileptons', '2.44', 12*l)
for a, b in ((q1, '0.95'), (q2, '0.87'), (l, '0.20')):
    row('beginning-without-inflation', 'share left of one kind', b, a)
row('beginning-without-inflation', 'omega_b if the units on leptons had the other sign', '0.0220',
    sky.ob*(27*q1 + 27*q2 - 3*l)/57/f)
row('beginning-without-inflation', 'units with an even weight to a network, 18 and 3', '9.74',
    12*(9*q1 + 9*q2 + 3*l)/21)
row('beginning-without-inflation', 'omega_b of these', '0.0209', sky.ob*(9*q1 + 9*q2 + 3*l)/21/f)
row('beginning-without-inflation', 'f_BL', '0.8756', (27*q1 + 27*q2 + 3*l)/57,
    note="the network's, by its three shares", unit=1e-3)
row('beginning-without-inflation', 'units left', '10.51', n)
spread = sqrt(12*((27*q1**2 + 27*q2**2 + 3*l**2)/57 - f**2))
row('relic-closure', "scatter of what is left of one horizon's twelve", '0.6', spread)
row('relic-closure', 'horizons for one relic', '6e11', exp(E['dS'])/24, some=0.07)
row('L sec:baryogenesis', 'scatter of what is left of twelve units', '0.6', spread)
row('L sec:darkmatter', 'horizons for one relic', '6e11', exp(E['dS'])/24, some=0.07)
# the plasma in equilibrium only some time after the end: 72/(lambda^2 T) by simulations of gauge quanta (arXiv:1405.6318)
plasma = asymmetry.Plasma(ours().s, E['T'])
y = plasma.couplings(2*log(pi*plasma.start/ours().s.G))
for name, colors, g2, printed in (('color', 3, y[2], '0.15'), ('the weak force', 2, y[1], '0.3')):
    lam = colors*g2
    row('condensation-end', 'e-folds to equilibrium, ' + name, printed,
        log(1 + 72/(1 - 0.12*log(lam))/lam**2*plasma.start/plasma.hubble))
for late, printed in ((0.3, '0.0005'), (1, '0.003')):
    row('beginning-without-inflation', 'f_BL if the reactions begin %g e-folds later, more by' % late, printed,
        asymmetry.share_left(ours().s, E['T']*exp(-late)) - f)
row('beginning-without-inflation', 'their error', '0.03', 12*0.0026)
row('beginning-without-inflation', 'units that Planck asks for', '10.456', n*(0.02237*1.0018)/sky.ob)
row('beginning-without-inflation', 'units that the latest data ask for', '10.491', n*ob/sky.ob)
row('beginning-without-inflation', 'error, Planck', '0.070', n*0.00015/sky.ob, unit=1e-3)
row('beginning-without-inflation', 'error, latest', '0.044', n*eb/sky.ob, unit=1e-3)
row('beginning-without-inflation', 'e-folds of a matter-like phase that halve the densities', '0.92',
    4/3*log(2))
row('beginning-without-inflation', 'quarks alone', '10.95', 6*(q1 + q2))
row('beginning-without-inflation', 'with one multiplet of each of five sterile networks', '9.66', n*57/62)
row('beginning-without-inflation', 'leptons alone', '2.44', 12*l)
# B left for each B made: the sphalerons' share of B - L, times what is left, times (B - L)/B
for L, s, b in ((0, '0.54', '0.18'), (-0.5, '0.42', '0.21'), (-1, '0.37', '0.25')):
    row('beginning-without-inflation', 'B_f/B_i at L/B = %g'%L, b, P.c_sph*float(s)*(1 - L), some=0.03
        if L == -1 else 0, note='from the rounded share')
# the scattering's end: (1 to 6) sum m^2 T^3/(pi^3 v^4) = H
MPl = 1.220890e19
m2 = 8.66e-12**2 + 49.9e-12**2
g = 106.75
v = 174.0
for k, b in ((1, '1.6e13'), (6, '2.6e12')):
    row('beginning-without-inflation', 'T_*, at %d times the rate'%k, b, 1.66*sqrt(g)/MPl*pi**3*v**4/(k*m2))
# next order of the susceptibilities: a boson of the mass 0.34 T, and the thermal mass itself at 3e12 GeV
I = lambda m: quad(lambda k: k*k*exp(sqrt(k*k + m*m))/(exp(sqrt(k*k + m*m)) - 1)**2, 0, 60)[0]
row('beginning-without-inflation', "loss of the Higgs quanta's susceptibility, %", '15',
    100*(1 - I(0.34)/I(1e-6)))


# leftovers without an excess: annihilation freezes out
def left(m, sv, g=2, gs=None):
    """bodies per photon left of a symmetric pair, by the equation of Lee and Weinberg; m in GeV, sv the rate in
    GeV^-2"""
    from scipy.integrate import solve_ivp
    gs = gs or 10.75
    lam = sqrt(pi/45)*sqrt(gs)*MPl*m*sv
    yeq = lambda x: 45/(4*pi**4)*g/gs*x**2*__import__('scipy.special', fromlist=['kn']).kn(2, x)
    s = solve_ivp(lambda x, y: [-lam/x**2*(y[0]**2 - yeq(x)**2)], (5, 3000), [yeq(5)], method='Radau',
                  rtol=1e-6, atol=1e-30)
    Y = s.y[0, -1]
    return Y


# s/n_gamma today
sg = 7.04
me = GEV
a = 1/137.036
Ye = left(me, pi*a*a/me**2, gs=10.75)*sg
row('beginning-without-inflation', 'photons for one electron left', '1e16', 1/Ye, some=0.6,
    note="about; Lee and Weinberg's equation, pi alpha^2/m^2")
Yn = left(0.93827, 1.6/0.13957**2, g=4, gs=10.75)*sg
row('beginning-without-inflation', 'photons for one nucleon left', '2e18', 1/Yn, some=0.6,
    note="about; a rate of 1 to 2 over the pion's mass squared")
row('beginning-without-inflation', 'electrons in the Hubble volume', '5e71', N/1e16, some=0.2, note='some')
row('beginning-without-inflation', 'the electron over light at last scattering', '7e5',
    511e3/(2.701*8.617333e-5*2.7255*1090.7), some=0.06)
# Sec. S36 (Nucleosynthesis)
yp = our('helium')
for m, e, s, q in ((0.2458, 0.0013, '-1.8', '-0.93'), (0.2448, 0.0033, '-0.4', '-0.53')):
    row('helium', 'helium against %.4f'%m, s, (yp - m)/e)
    row('helium', 'the same, %', q, 100*(yp/m - 1), some=0.02)
row('helium', 'against 0.2402(40), in errors', '0.8', (yp - 0.2402)/0.004)
eta, tn = 1e10*sky.eta, our('tau_n')
row('deuterium-lithium', 'eta', '6.15', eta)
DH = lambda r, e0, t0, x, t=tn: r*(eta/e0)**(-1.634)*(t/t0)**0.418
Li = lambda r, e0, t0, t=tn: r*(eta/e0)**2.118*(t/t0)**0.429
e2 = 0.02242*273.754
row('deuterium-lithium', 'D/H, the first network here', '2.45', DH(2.493, 6.123, 879.4, 0))
row('deuterium-lithium', 'Li/H, the first', '4.94', Li(4.926, 6.123, 879.4))
row('deuterium-lithium', 'D/H, the second', '2.41', DH(2.439, e2, 879.4, 0))
row('deuterium-lithium', 'Li/H, the second', '5.45', Li(5.46, e2, 879.4))
row('deuterium-lithium', "D/H, the first group's latest", '2.45', DH(2.506, 6.104, 878.3, 0))
a1, a2 = DH(2.493, 6.123, 879.4, 0), DH(2.439, e2, 879.4, 0)
row('deuterium-lithium', "share of the neutron's lifetime in deuterium, %", '0.8', 100*(1 - (tn/878.3)**0.418))
row('deuterium-lithium', 'D/H with the measured lifetime, the first', '2.47', DH(2.493, 6.123, 879.4, 0, 878.3))
row('deuterium-lithium', 'the second', '2.43', DH(2.439, e2, 879.4, 0, 878.3))
row('deuterium-lithium', 'errors of eta and the lifetime, deuterium', '0.02',
    hypot(1.634*0.0026/f, 0.418*13.3/our('tau_n'))*2.44)
newest, second = DH(2.506, 6.104, 878.3, 0), DH(2.439, e2, 879.4, 0)
errors = np.array([0.083*newest/2.506, 0.037*second/2.439])
weights = errors**-2/sum(errors**-2)
own = hypot(1.634*0.0026/f, 0.418*13.3/our('tau_n'))*2.44
row('deuterium-lithium', 'the mean of the two', '2.416', weights@[newest, second])
row('deuterium-lithium', 'its error, with our share', '0.039', hypot(sum(errors**-2)**-0.5, own), unit=0.001)
row('deuterium-lithium', 'the same with common errors', '0.048', hypot(weights@errors, own))
row('deuterium-lithium', 'the same, lithium', '0.05', hypot(2.118*0.0026/f, 0.429*13.3/our('tau_n'))*5.2,
    unit=0.02)
close()
