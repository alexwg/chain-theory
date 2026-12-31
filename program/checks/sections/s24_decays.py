"""Sec. S24, Decays: the muon's ways, the W's share, the Higgs boson's channels, positronium, the tau, the
neutron.
"""
import math

import numpy as np
from scipy import integrate, optimize

from ours import AINV, AL, chain, CLOSED, HBAR, MEEV, MMU, MTAU, our, OWN, V, YEAR
from ledger import close, row


pi = math.pi
x_ = AL/pi
Lg = math.log(AINV)


def vcb(f):
    """|V_cb| with every exchange weighed f times"""
    t = chain._texture
    def mod(x, **k):
        out = []
        for M in t(x, **k):
            M = np.array(M, complex)
            D = np.diag(np.diag(M))
            N = M - D
            N[1, 2] *= f
            N[2, 1] *= f
            out.append(D + N)
        return tuple(out)
    chain._texture = mod
    try:
        return abs(chain.quark_ratios(OWN['top_scale'])[2][1, 2])
    finally:
        chain._texture = t


row('sum-over-sequences', '|V_cb| with one entry taking both, amplitudes', '0.082', vcb(2))
row('sum-over-sequences', 'the same, chances', '0.059', vcb(math.sqrt(2)))
i3 = integrate.dblquad(lambda b, a: a*b*(2 - a - b) if a + b >= 1 else 0, 0, 1, 0, 1, epsabs=1e-9)[0]
row('decay-ways', 'integral of x1 x2 x3, 7/60', '0.11667', i3)
row('decay-ways', 'mean chance, 5/14', '0.35714', 60/7/24)
Fx = lambda x: 1 - 8*x + 8*x**3 - x**4 - 12*x*x*math.log(x)
mw = OWN['MW']
row('decay-ways', '1 - F for the muon', '1.87e-4', 1 - Fx(MMU**(-2)))
row('decay-ways', 'photons, first order', '-4.2e-3', x_/2*(25/4 - pi*pi))
row('decay-ways', 'second order', '3.6e-5', 6.74*x_**2)
row('decay-ways', "the W's line", '1.0e-6', 0.6*(MMU/mw)**2)
a = 0.121/pi
K = 1 + a + 1.409*a*a - 12.77*a**3 - 80.0*a**4
row('decay-ways', 'gluons at 0.121', '1.040', K)
row('decay-ways', 'B(W to l nu), percent', '10.83', OWN['BRW']*100)
row('decay-ways', 'the same from K=1.039', '0.1083', 1/(3 + 6*1.039))
row('decay-ways', 'K less gluons, percent', '0.05', (K - (1/OWN['BRW'] - 3)/6)*100, within=2)
# channels of the Higgs boson
ch = [(0.94, 0.11), (1, 0.08), (1.02, 0.08), (0.91, 0.09), (1.10, 0.06), (1.31, 0.29)]
pu = [(1 - m)/e for m, e in ch]
for (m, e), q, t in zip(ch, ('+0.5', '0.0', '-0.3', '+1.0', '-1.7', '-1.1'), 'bb WW ZZ tautau gg mumu'.split()):
    row('decay-channels', f'channel {t}, pull', q, (1 - m)/e, within=0.51)
row('decay-channels', 'chi-squared of the six', '5.3', sum(q*q for q in pu))


def hv(mh, mv, w):
    """width of H to V V*, one off shell, up to a constant"""
    f = lambda s: math.sqrt(max((mh*mh - mv*mv - s)**2 - 4*mv*mv*s, 0))*((mh*mh - mv*mv - s)**2
            + 8*mv*mv*s)/((s - mv*mv)**2 + (mv*w)**2)/mh**3
    return integrate.quad(f, 0, (mh - mv)**2, limit=300)[0]


G = lambda mh: np.array([0.58*mh/125.18, 0.22*hv(mh, 80.36, 2.09)/hv(125.18, 80.36, 2.09), 0.082*(mh/125.18)**3,
                         0.063*mh/125.18, 0.029*mh/125.18, 0.026*hv(mh, 91.19, 2.496)/hv(125.18, 91.19, 2.496)])
B = lambda mh: G(mh)/G(mh).sum()
r = B(125.18 + 0.23)/B(125.18) - 1
row('decay-channels', 'move of the W share, percent', '2', r[1]*100)
row('decay-channels', 'of the Z share', '2', r[5]*100, within=0.6)
row('decay-channels', 'of b and tau', '1', -r[0]*100, within=0.6)
row('decay-channels', 'E/m in the ring', '29.30', math.hypot(3.094, 0.1056584)/0.1056584)
row('decay-channels', 'D, nats', '3.38', math.log(math.hypot(3.094, 0.1056584)/0.1056584))
row('decay-channels', 'lifetime in the ring', '64.4', 2.19691*29.30)
bb = OWN['nu']['bb']*MEEV*1e3
row('decay-channels', 'm_bb, meV', '2.57', bb)
row('decay-channels', 'half-life, low', '4.5e28', 3.8e26*(28/2.57)**2)
row('decay-channels', 'half-life, high', '8.6e29', 3.8e26*(122/2.57)**2)
row('decay-channels', 'lowest reach over ours', '1.8', 4.7/bb)
row('decay-channels', 'in half-life', '3', (4.7/bb)**2)
HZ = MEEV/HBAR/1e6
gp = 0.5*AL**5*(1 - (5 - pi*pi/4)*x_ + 2*AL**2*Lg + 5.3986*x_**2 - 1.5*AL**3/pi*Lg**2 - 7.919*AL**3/pi*Lg)
go = 2*(pi*pi - 9)/9/pi*AL**6*(1 - 10.286615*x_ - AL**2/3*Lg + 45.06*x_**2 - 1.5*AL**3/pi*Lg**2
                               + 5.517*AL**3/pi*Lg)
hl = 0.75*AL**3/pi*Lg**2
row('lifetimes', 'para rate, 1/us', '7989.618', gp*HZ)
row('lifetimes', 'its error', '0.018', 0.5*AL**5*HZ*math.hypot(hl, 0.0033*x_**2))
row('lifetimes', 'ortho rate, 1/us', '7.039979', go*HZ)
row('lifetimes', 'its error', '0.000019', 2*(pi*pi - 9)/9/pi*AL**6*HZ*math.hypot(hl, 0.26*x_**2))
# the tau
ME, MM, MT = 1.0, MMU, MTAU
FT = lambda M, m: Fx((m/M)**2)*(1 + 0.6*(M/mw)**2 + 1.8*(m/mw)**2)
am = 1/CLOSED['alpha_eff_muon']
rt = FT(MT, MM)/FT(MT, ME)
row('lifetimes', 'tau to mu over tau to e', '0.97257', rt)
# alpha at the mass of the tau, the usual scheme
at = 1/133.476
rc = lambda a_: 1 + a_/2/pi*(25/4 - pi*pi)
rr = (MT/MM)**5*FT(MT, ME)*rc(at)/(FT(MM, ME)*rc(am))
row('lifetimes', 'tau to e over muon to e', '1346126', rr, within=60)
Rt = OWN['R_tau']
tm = 1/OWN['G_mu']*HBAR/MEEV
row('lifetimes', "the muon's lifetime, us", '2.1969', tm*1e6)
row('lifetimes', 'R_tau', '3.633', Rt)
row('lifetimes', "the tau's lifetime, fs", '291.1', tm/rr/(1 + rt + Rt)*1e15)
row('lifetimes', 'its error, fs', '1.7', our('tau_lifetime')*0.032/(1 + rt + Rt))
row('lifetimes', 'isospin breaking, 1% of the rate, fs', '1.9', our('tau_lifetime')*0.01*Rt/(1 + rt + Rt))
row('lifetimes', 'long by', '0.13%', our('tau_lifetime')/290.77 - 1)
row('lifetimes', 'errors of the experiment', '2.6', (our('tau_lifetime') - 290.77)/0.14)
need = (our('tau_lifetime')/290.77 - 1)*(1 + rt + Rt)/Rt
row('lifetimes', 'R_tau larger by', '0.2%', need)
row('lifetimes', "of the lattice's error", '0.25', need*Rt/0.032, within=5)
row('lifetimes', 'of the isospin breaking of 1%', '0.2', need/0.01)
row('lifetimes', 'time of orthogonality, s', '6e-24', HBAR/(MEEV*(MMU - 1)))
row('lifetimes', 'over the lifetime', '3e-18', HBAR/(MEEV*(MMU - 1))/2.19698e-6)
QG = (MMU - 1)*MEEV*2.19698e-6/HBAR
pw = 5
n = optimize.brentq(lambda n: -n/2 + math.log(QG)*(pw + 2) + (pw + 1)*math.log(n)*1 - math.lgamma(pw + 1)
                    + math.log(2*pi) - 0, 100, 2000)
row('lifetimes', 'lifetimes until the exponential law ends, estimate', '630', n, within=8,
    note='amplitude with the rate rising as the fifth power of the energy')
# radiative decays of the neutrinos: Majorana, one loop
nu = OWN['nu']
m = np.array(nu['m'])
GF = 1/math.sqrt(2)/OWN['v']**2
ml = np.array([1, MMU, MTAU])
# mixing matrix from the program's angles
s12, s13, s23, dl = nu['s12'], nu['s13'], nu['s23'], math.radians(nu['delta'])
c = lambda s: math.sqrt(1 - s)
q = math.sqrt
e = complex(math.cos(dl), math.sin(dl))
U = np.array([[c(s12)*c(s13), q(s12)*c(s13), q(s13)/e], [-q(s12)*c(s23) - c(s12)*q(s23)*q(s13)*e,
        c(s12)*c(s23) - q(s12)*q(s23)*q(s13)*e, q(s23)*c(s13)],
              [q(s12)*q(s23) - c(s12)*c(s23)*q(s13)*e, -c(s12)*q(s23) - q(s12)*c(s23)*q(s13)*e, c(s23)*c(s13)]])
ph = np.exp(0.5j*np.radians([0, nu['a21'], nu['a31']]))
UM = U*ph


def rad(i, j):
    g = (UM[:, j].conj()*UM[:, i]*(ml/mw)**2).sum()/1.0
    k = AL/2*(3*GF/32/pi**2)**2*((m[i]**2 - m[j]**2)/m[i])**3
    # Majorana: twice Dirac's (m_i^2 + m_j^2)|g|^2 for m_j << m_i
    return 1/(2*k*((m[i] + m[j])**2*g.imag**2 + (m[i] - m[j])**2*g.real**2))*HBAR/MEEV/YEAR


r21, r31, r32 = rad(1, 0), rad(2, 0), rad(2, 1)
t3 = 1/(1/r31 + 1/r32)
row('lifetimes', 'nu_2 radiative, years', '3e47', r21)
row('lifetimes', 'nu_3 radiative, years, by the one channel', '2e43', min(r31, r32))
row('lifetimes', 'by the other', '4e43', max(r31, r32))
# the neutron, with the program's axial charge at our quark masses, 1.264(9)
Vud = OWN['V'][0][0]
gA, rcA = our('g_A'), 1.020
T = lambda g, k=4908.6: k/Vud**2/(1 + 3*g*g)
g = gA*1.020
dg = math.hypot(0.009*1.02, 0.006*gA)
T2 = our('tau_n')/T(g)
row('top-width', 'g_A', '1.289', g)
row('top-width', 'its error', '0.012', dg)
row('top-width', "the neutron's lifetime, s", '863.2', T(g), within=2)
row('top-width', 'its error, s', '13.3', math.hypot(T(g)*6*g*dg/(1 + 3*g*g), T(g)*1.9/4908.6),
    note='the second value, with the same g_A, has 13.3')
row('top-width', 'error of the second value', '13.3', our('tau_n')*6*g*dg/(1 + 3*g*g), within=1.1)
for r_, t in ((1.008, '880'), (1.030, '849')):
    row('top-width', f'lifetime at a correction of {r_}', t, T(gA*r_))
row('top-width', 'below the bottles, sigma', '40', (878.3 - our('tau_n'))/0.4)
row('top-width', 'below the bottles, percent', '1.8%', 1 - our('tau_n')/878.3)
row('top-width', 'error with the range of the correction', '20',
    our('tau_n')*6*g*math.hypot(0.009*1.02, 0.012*1.264)/(1 + 3*g*g))
row('top-width', 'v by the counts lower by', '0.0008%', 1 - V/246.21965)


def f(D):
    h = lambda E: (lambda k: k*E*(D - E)**2*(lambda y: y/(1 - math.exp(-y)))(2*pi*AL*E/k))(math.sqrt(E*E - 1))
    return integrate.quad(h, 1, D)[0]


D0 = 1.29333251e6/MEEV
fr = lambda M: our('tau_n')*f(D0)/f(M*1e6/MEEV)
row('top-width', 'lifetime at our own difference, s', '135', fr(our('m_n-m_p')), within=2)
row('top-width', 'lifetime at 1.75+0.21 MeV, minutes', '1', fr(1.96)/60)
row('top-width', 'lifetime at 1.75-0.21 MeV, minutes', '5', fr(1.54)/60)
row('top-width', 'f tau, s', '1456', our('tau_n')*1.6887)
row('top-width', 'its error', '22', 13.3*1.6887)
row('top-width', 'measured f tau', '1483.2', 878.3*1.6887)
row('top-width', 'its error', '7', 4*1.6887)
k2 = our('tau_n')/863.2
row('top-width', 'lifetime with the measured g_A', '878.3', T(1.2753)*k2, within=0.6)
row('top-width', 'its error', '1.5', 878.3*6*1.2753*0.0013/(1 + 3*1.2753**2))
row('top-width', 'g_A asked for', '1.2753', optimize.brentq(lambda y: T(y)*k2 - 878.3, 1.2, 1.35))
row('top-width', 'product too high, percent', '1.1', (g/1.2753 - 1)*100, within=0.6)
row('top-width', 'its error', '0.9', dg/g*100)
row('top-width', 'lifetime at g_A = 1.278', '874.8', T(5/3*(1 - 16/(81 + 63*0.431)*(1 + 4/3*0.431)))*k2,
    note='with g_A = 1.2784 (p:emission-probability-flips-count)')
row('top-width', '|V_ud| above the measured mean, sigma', '1.1', (Vud - 0.97387)/0.00060)
row('top-width', 'width of the Higgs boson, sigma', '-0.2', (4.137 - 4.46)/1.34)
row('top-width', 'the same, percent', '-7.2%', 4.137/4.46 - 1)
close()
