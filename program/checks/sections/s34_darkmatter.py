"""Sec. S34, Dark matter: the relic's cost and its alternatives, twelve units in a horizon, the relics today."""
import math

from scipy.optimize import brentq
from scipy.special import lambertw

from ours import CLOSED, DENSITY, GEV, GN, LNT, our, OWN
from ledger import close, row
from plateau import dens, MPR, theta


pi, ln = math.pi, math.log
Mb = OWN['Ma']*GEV
dS, He, mX = CLOSED['relic_entropy'], CLOSED['H_end'], CLOSED['relic']
Ne = 4*pi/He**2
ob, oc = DENSITY['ob'], DENSITY['oc']
row('relic-closure', 'm_X, 10^12 GeV', '9.822', mX*Mb/1e12)
row('relic-closure', 'its entropy', '30.23', float(-2*lambertw(-math.sqrt(3*pi)*mX, -1).real))
row('relic-closure', 'entropy of the horizon', '1.12e14', Ne*LNT)
row('relic-closure', 'H_e, 10^12 GeV', '2.041', He*Mb/1e12)
row('relic-closure', 'next order', '1e-13', mX*He/4/LNT)
row('relic-closure', 'omega_b at half the temperature', '0.069', dens(mass=2)[0])
row('relic-closure', 'one state against none', '7e-14', math.exp(-dS))


def cost(E):
    """H over ours if a relic costs 2 pi E(h)/H, with E in units of m_X and h in units of our H_e; then omega_b
    and omega_c over ours"""
    f = lambda h: ln(1/h**2) - dS*E(h)/h + dS
    h = brentq(f, 0.6, 3.0)
    return h, h**1.5, h**1.5*math.exp(dS - dS*E(h)/h)


x = He/mX
k = pi
row('relic-closure', 'omega_b if it paid for the lowest wave in a ball', '0.036',
    ob*cost(lambda h: math.sqrt(1 + (k*h*x)**2))[1],
    note='a round wave in a ball of the radius 1/H_e, k = pi H_e')
for c, a, b, d, w in ((0.75, '1.8%', '2.7%', '6%', 'plasma'), (2.25, '5.7%', '9%', '21%', 'motion'),
                      (-2.25, '-4.8%', '-7%', '-16%', 'de Sitter')):
    h, u, v = cost(lambda h: math.sqrt(1 + c*(h*x)**2))
    row('relic-closure', f'no spin, {w}: H_e', a, h - 1)
    row('relic-closure', f'no spin, {w}: omega_b', b, u - 1, within=0.6)
    row('relic-closure', f'no spin, {w}: omega_c', d, v - 1, within=0.6)
q = dens(w=0.5)
hi = q[0]*q[1]/2/oc
row('relic-closure', 'one state in the weight too, omega_c', '9%', hi - 1)
pl = cost(lambda h: math.sqrt(1 + 0.75*(h*x)**2))[2]
row('relic-closure', 'in the plasma, lower', '-47%', pl/2 - 1)
row('relic-closure', 'or higher', '16%', pl*hi - 1, within=1)
row('relic-closure', 'twice the chance', '0.0217', dens(w=2)[0])
row('relic-closure', 'relics if each bit closed, too many', '7e12', math.exp(dS)/2)
row('relic-closure', 'high-temperature share, larger by', '6%', 28/79/0.3328 - 1)
row('relic-closure', 'dark over baryonic', '5.315', oc/ob)
row('relic-closure', 'its error, by the sphalerons and f_BL', '0.018',
    5.323*math.hypot(0.0005/0.3328, 0.0026/0.8756))
row('relic-closure', 'a bit over the radius', '3e-7', He)
row('relic-closure', "energy of a unit at a bit, over the relic's", '7e5', 1/mX)
whole = 2/3/He
Qh = whole*12*math.exp(-dS)
row('relic-closure', 'links kept whole for each severed', '2e6', whole)
row('relic-closure', 'closings kept whole', '2e-6', Qh)
row('relic-closure', 'to a part in, millions', '3', 6/Qh/1e6)
row('relic-closure', 'chance of the partner', '3e-7', 2*Qh/12, within=0.6)
row('relic-closure', 'one in every horizon takes, by the bound of coverings', '17', 12*1.4309, within=1)
row('relic-closure', 'never two allows', '9', 12*pi/math.sqrt(18))
row('relic-closure', 'units at q=0.02', '12.2', 12/0.98)
row('relic-closure', 'q that the densities allow, two errors', '0.0025', 12.03/12 - 1)
row('relic-closure', 'units at q=0.06', '12.8', 12/0.94)
for q_, t in ((0.02, '1.9'), (0.06, '6')):
    row('relic-closure', f'dark matter for each unit at q={q_}', t,
        math.exp(dS - cost(lambda h: 1 + q_)[0]**(-1)*dS), within=1.2)
row('relic-closure', 'units side by side', '5e7', 24*whole, within=0.8)
row('relic-closure', 'one after another, units', '9', 24*0.384)
row('relic-closure', 'omega_b', '0.017', ob*9/12)
row('relic-closure', 'as dense as balls lie', '0.033', ob*2*pi/math.sqrt(18))
ba, wp = (36*pi)**(1/3), 5.2883
row('relic-closure', 'cells with the bits on their faces', '0.0257', ob*(wp/ba)**1.5)
row('relic-closure', "cells with a ball's volume", '0.0246', ob*wp/ba)
row('relic-closure', 'share that the data ask for', '0.500', 11.99/24)
row('relic-closure', 'closed twice', '0.0450', 2*ob)
fb = 0.8756
row('relic-closure', 'n_BL (f_BL)', '10.51', 12*fb)
row('relic-closure', 'its error', '0.03', 12*0.0026)
row('relic-closure', 'entropy, least time', '0.9993', math.exp(-0.75*math.sqrt(He/MPR)))
row('relic-closure', "eta's coefficient", '0.0763', CLOSED['eta']/(12*fb)/(He/MPR)**1.5)
row('relic-closure', 'eta, 10^-10 (f_BL)', '6.15', CLOSED['eta']*1e10)
row('relic-closure', 'omega_b (f_BL)', '0.02252', ob)
row('relic-closure', 'its error', '0.00008', ob*math.hypot(0.0026/0.8756, 0.0005/0.3328))
row('relic-closure', 'relics to a horizon', '1.78e-12', 24*math.exp(-dS))
row('relic-closure', 'omega_c', '0.1197', oc)
n = oc*1.05371e-5/(mX*Mb)
row('relic-closure', 'one relic to a cube of, km', '19.8', n**(-1/3)/1e5)
nl = 0.4/(mX*Mb)
row('relic-closure', 'near the Earth, m', '2.9e2', nl**(-1/3)/100, note='0.4 GeV to a cubic centimeter')
row('relic-closure', 'through a square meter a second', '0.01', nl*2.5e7*1e4)
row('relic-closure', 'mass, pg', '17.5', mX*Mb*1.78266192e-24*1e12)
l = lambda e_: ln(dens(mass=1 + e_)[0]*dens(mass=1 + e_)[1])
p = (l(1e-4) - l(-1e-4))/2e-4
row('relic-closure', 'power of m_X in omega_c', '4.75', p)
row('relic-closure', 'own gravity', '6e-13', mX**2/4/LNT)
row('relic-closure', "a muon's factor, omega_c", '0.42%', p*0.0008768)
q = dens(mass=1.0008768)
th = theta(b=q[0]/ob, c=q[0]*q[1]/oc) - theta()
row('relic-closure', 'the angle then, sigma', '-0.4', (our('theta_MC') + th - 1.04066)/0.00024)
row('relic-closure', 'share of light, m_X/M_a', '1e-6', mX)
up = 0.5/OWN['s2_Ma']
row('relic-closure', 'two ends raised, omega_c', '37%', up**p - 1)
row('relic-closure', 'all four', '88%', up**(2*p) - 1)
row('relic-closure', 'the muon over the electron', '11%', up**1.5 - 1)
row('relic-closure', 'plasma, both densities', '0.03%', 0.10/105.17/4, within=1)
row('relic-closure', 'the time of the heat', '0.03%', 0.4*0.75*math.sqrt(He/MPR))
row('relic-closure', 'motion for 0.31%', '0.0021', 0.0031/1.5)
row('relic-closure', 'its error', '0.0012', 0.0018/1.5)
row('relic-anatomy', 'two bare spokes, mass', '0.79', (32/36)**2)
row('relic-anatomy', 'lightest without (2,4) links', '4.3', (75/36)**2)
Mk = Mb*1.78266192e-27
row('relic-anatomy', 'self-scattering at M_a, cm^2/g', '3.6e-46', 16*pi*GN**2*Mk*100/3e5**4*10)
close()
