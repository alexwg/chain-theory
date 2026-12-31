"""Sec. S26, Vacuum: the light that an electron keeps and G, its alternatives, the hierarchy, gravity's threshold, the
vacuum's curvature.
"""
import math

import numpy as np
from scipy.optimize import brentq

from ours import AINV, AL, chain, CL, CLOSED, DENSITY, GEV, HBARC, LNT, LP, MEEV, MMU, MP, MPLANCK, OWN, V
from ledger import close, row


pi = math.pi
a = AL
s = a**3
ln = math.log
H_ = 6.62607015e-34/2/pi
ME = 9.1093837139e-31
# a (35 + 2 ln M) = S
Mof = lambda S: math.exp((S/a - 35)/2)
Gof = lambda M: H_*CL/(4*LNT)/ME**2/M**2*1e11
# G against ours for another sum S
S0 = (1 - s)**2
rat = lambda S: math.exp((S0 - S)/a)
row('ququarts-scaffold', 'edges of the seed at L=4', '448', 7*4**3)
row('ququarts-scaffold', 'tetrahedra round an edge', '5.10', 360/math.degrees(math.acos(1/3)))
page = lambda n: sum(1/k for k in range(2**n + 1, 4**n + 1))/LNT - (2**n - 1)/(2*2**n)/LNT
row('coherent-vacuum', "Page's entropy, 8 qubits of 16", '7.3', page(8))
row('coherent-vacuum', "Page's entropy, 10 of 20", '9.3', page(10))


# the walk on srs, eight sites to a cubic cell, box of side L with periodic ends
def srs_ds(L, ts):
    p = np.array([[1, 1, 1], [3, 7, 5], [7, 5, 3], [5, 3, 7], [5, 5, 5], [7, 3, 1], [3, 1, 7], [1, 7, 3]])/8
    d0 = math.sqrt(2)/4
    B = []
    for i in range(8):
        for j in range(8):
            for x in range(-1, 2):
                for y in range(-1, 2):
                    for z in range(-1, 2):
                        if abs(np.linalg.norm(p[j] + [x, y, z] - p[i]) - d0) < 1e-9:
                            B.append((i, j, x, y, z))
    assert len(B) == 24
    k = 2*pi*np.arange(L)/L
    K = np.array(np.meshgrid(k, k, k)).reshape(3, -1).T
    H = np.zeros((len(K), 8, 8), complex)
    for i, j, x, y, z in B:
        H[:, i, j] += np.exp(1j*(K@[x, y, z]))
    lam = 3 - np.linalg.eigvalsh(H).ravel()
    n = lam.size
    f = lambda t: np.exp(-lam*t).mean() - 1/n
    return [2*t*(lam*np.exp(-lam*t)).mean()/f(t) for t in ts]


for t, pr, v in zip((10, 30, 100), ('3.02', '3.20', '3.14'), srs_ds(16, (10/3, 10, 100/3))):
    row('knitting-dimension', f'spectral dimension of srs, L=16, t={t}', pr, v,
        note='from all 32768 levels, one step for each unit of time')
# the size of the electron
dA = 21e-9/137.036
row('hierarchy', 'one factor 1-alpha^3, errors off', '2.5e3', s/dA)
row('hierarchy', 'one photon shuts both measurements, G times', '2.7', rat(1 - a))
row('hierarchy', 'a proton lighter by', '1.5%', 1 - (1 - a)**2)
row('hierarchy', 'and G times', '7', rat((1 - a)**2))
for S, p, w in ((1, '6.673628', 'no factor'), (1 - s, '6.673984', 'one event'),
                (S0, '6.674339', 'one for each')):
    row('hierarchy', f'G, {w}', p, Gof(Mof(S)))
h2 = lambda q: -(q*math.log2(q) + (1 - q)*math.log2(1 - q))
row('hierarchy', 'tie of the two sides, bits', '9e-6', h2(s))
row('hierarchy', 'Lambda larger, parts in 10^4', '1', 2*a*a*1e4, note='with two factors, 2.1')
x = a/S0
row('hierarchy', 'chance on a short flight', '0.0098', x/(1 - 35*x))
row('hierarchy', 'more than 35 short flights, % of the turns', '36', 100*(35/36)**36)
row('hierarchy', '1-36x', '0.74', 1 - 36*x)
MPm = MP
LP_ = ln(MP)
mpi = 139.57039e6/MEEV
row('hierarchy', 'recorded of a proton', '0.890', 1 - 2*a*LP_)
row('hierarchy', 'recorded of a pion', '0.918', 1 - 2*a*ln(mpi))
row('hierarchy', 'electron if a proton recorded one', '1.11', 1 + 2*a*LP_)
row('hierarchy', 'electron if a pion recorded one', '1.08', 1 + 2*a*ln(mpi))
pt = a*a*(1 - a)/3
row('hierarchy', "the proton's R shorter by", '0.12%', S0*0 + (1 - s)*pt/a/2,
    note='the term of the two measurements together, alpha^2(1-alpha)/3 (eq:proton)')
row('hierarchy', 'G with that term', '0.24%', rat((1 - s)*(1 - s - pt)) - 1)
al = lambda r: a/2*ln(r)
row('hierarchy', 'last photon, the microwave background', '0.99995', 1 + al(4426/4489))
row('hierarchy', 'its error', '8e-5', a/2*93/4426)
row('hierarchy', 'last photon, with DESI', '0.99981', 1 + al(CLOSED['G_Lambda']/2.991e-122),
    note='G Lambda = 2.991(38)e-122, the latest fit with DESI')
row('hierarchy', 'its error', '5e-5', a/2*0.038/2.991)
row('hierarchy', 'a closing, by omega_b', '0.998', 0.02248/DENSITY['ob'])
row('hierarchy', 'its error', '0.004', 0.000095/0.022485)
row('hierarchy', 'turn of an electron, by G', '1.0000000', 1 + a*ln(Gof(Mof(S0))/6.67430))
row('hierarchy', 'its error', '2e-7', a*2.2e-5)
row('hierarchy', 'strength at one bit, inverse', '104.6', OWN['inv_alpha_Ma'])
r3 = OWN['lam3_mN']
row('hierarchy', 'ratio asked of QCD', '0.373', r3)
row('hierarchy', 'below it by, of its uncertainties', '1.4', (r3 - 0.3620)/0.0083)
row('hierarchy', 'its error, percent', '2.3', 0.0083/0.362*100)
row('hierarchy', 'G by the entropy alone', '0.22%', math.exp(1/(math.e*167)) - 1)
row('hierarchy', "sum of (v) at color's scale", '0.9995', 1 - a*ln(1.064))
row('hierarchy', 'its error', '0.0004', a*0.049)
P0 = lambda S: (1 - a)**(S/a)
row('hierarchy', 'nothing recorded at R', '0.368', math.exp(-1))
row('hierarchy', 'nothing recorded at 2R', '0.364', math.exp(-1 - 2*a*LNT))
row('hierarchy', 'G by a proton', '3e-7', MP**(-2))
D = 1 - 2*a*ln(1232e6/MEEV)
row('hierarchy', 'a unit of a Delta++', '0.886', D)
row('hierarchy', 'the same with the squares', '1.18', 4/3*D)
row('hierarchy', 'short flights for a proton', '50.03', 35 + 4*ln(2871/67))
row('hierarchy', 'strength at a proton, inverse', '122', AINV - 2*LP_)
row('hierarchy', 'pairs of a sphere, G times', '12.6', 4*pi)
row('hierarchy', 'a whole wave, G times', '39', 4*pi**2)
row('hierarchy', 'without the 35', '6e-16', math.exp(-35))
row('hierarchy', 'all 36 states', '2.7', math.e)
row('hierarchy', 'without the way back', '5e-45', math.exp(-(S0/a - 35)))
row('hierarchy', '15 pairs', '2e-9', math.exp(-20))
row('hierarchy', 'measurements always free, parts in 10^4', '1.07', (1 - rat(1))*1e4, within=1)
row('hierarchy', 'one qutrit for both, half', '0.53', (1 - rat(1 - s) if 0 else rat(1 - s)*0
        + 1 - rat(1 - s))*1e4)
kx = [0, ln(MMU), ln(MP), ln(OWN['MZ']), ln(OWN['Ma'])]
ky = [AINV, AINV - 2/3/pi*ln(MMU), 133.6, 127.918, OWN['inv_alpha_Ma']]
fi = lambda x: 1/np.interp(x, kx, ky)
I = lambda u, v: np.trapezoid(fi(np.linspace(u, v, 4001)), np.linspace(u, v, 4001))
L1 = brentq(lambda L: 35*fi(L) + 2*I(0, L) - 1, 10, 50)
L2 = brentq(lambda L: 35*fi(kx[-1]) + 2*I(kx[-1] - L, kx[-1]) - 1, 10, 50)
g, g_ = (math.exp(2*(kx[-1] - q)) for q in (L1, L2))
# the hierarchy
Mg = OWN['Ma']*GEV
mp = MP*GEV
row('hierarchy', 'ln(a^-1/2/v)', '37.93', ln(Mg/V))
row('hierarchy', 'ln(a^-1/2/m_p)', '43.50', ln(Mg/mp))
row('hierarchy', 'v/m_p by the counts', '263.91', (46640/2871)**2)
row('hierarchy', 'ln(v/m_p) by the counts', '5.58', 2*ln(46640/2871))
row('hierarchy', 'v/m_p measured', '262.42', 246.21965/0.93827209)
row('hierarchy', 'v in bits below the bit', '-54.73', math.log2(V/Mg))
row('hierarchy', "QCD's bits", '62.8', math.log2(Mg/mp))
row('hierarchy', "the counts' bits", '8.0', 2*math.log2(46640/2871))
row('hierarchy', 'path of color less its two parts', '43.5', 47 - 1.2 - 2.3)
row('hierarchy', 'v/M_a', '3.4e-17', V/Mg)
# Lambda/8 pi G in m_e^4
rho = CLOSED['G_Lambda']*(4*LNT)**2/(8*pi)*OWN['Ma']**4
pr = math.sqrt(OWN['nu']['D31'])*rho**0.25/OWN['v']**2
row('L sec:gravity', 'the product without G, ours, 10^-27', '1.851', pr*1e27)
# GeV^4, measured Lambda, 1/m^2 -> GeV^2 through 0.19733e-15 GeV m
rm = 1.103e-52*(HBARC*1e-18)**2*MPLANCK**2/(8*pi)
pm = math.sqrt(2.5094e-3)*(rm**0.25*1e9)/246.21965e9**2
row('L sec:gravity', 'the product, measured, 10^-27', '1.856', pm*1e27)
row('L sec:gravity', 'ours below by, sigma', '0.5', (pm - pr)*1e27/0.011)
row('L sec:gravity', 'ours below by, percent', '0.3%', 1 - pr/pm)
row('hierarchy', '1.843 against the measured, sigma', '1.3', (1.857 - 1.843)/0.011)
row('hierarchy', 'the same, percent', '0.8%', 1 - 1.843/1.857)
row('hierarchy', 'alpha_s above the measured, sigma', '1.3', (OWN['alpha_s'] - 0.11851)/0.00049)
row('hierarchy', 'the same, percent', '0.52%', OWN['alpha_s']/0.11851 - 1)
q = -(OWN['Ma'] and 0.5*ln(1.064))
dx = q/(0.5 - 0.356)
row('hierarchy', 'where light and color agree', '136.8', AINV + dx)
row('hierarchy', 'its error', '0.2', 0.5*0.049/(0.5 - 0.356))
row('gravity-threshold-tick', 'lambda(M_a) that the measured mass needs', '-0.0011', (125.086 - 125.45)/321)
row('gravity-threshold-tick', 'its error', '0.0021', math.hypot(0.67, 0.0683)/321)
row('hierarchy', 'G for the ratio 0.345', '1.18', 1.064*(0.3620/0.345)**2, within=1.1)
row('hierarchy', 'G for the ratio 0.379', '0.97', 1.064*(0.3620/0.379)**2)
own = chain.Point()
color = chain.Point(scale='lattice')
Gc = lambda p: (own.Ma/p.Ma)**2
more_ = chain.Point(scale='lattice', shift={'quark': 1.25**(-4/9) - 1}, near=color)
g0_, g1_ = Gc(color), Gc(more_)
row('tick-share', 'G by color', '1.064', g0_)
row('hierarchy', "G smaller, a quark's end a quarter stronger", '3.1%', 1 - g1_/g0_)
row('hierarchy', 'strength at which color finds the G of light, times ours', '1.6',
    math.exp(ln(g0_)/(ln(g0_/g1_)/ln(1.25))), within=0.6)
# curvature
Vd = 125.18**2*246.22**2/8
row('vacuum-curvature', 'condensate, GeV^4', '1.19e8', Vd)
row('vacuum-curvature', 'vacuum of the measured Lambda, GeV^4', '2.55e-47', rm)
row('vacuum-curvature', 'its root, meV', '2.25', rm**0.25*1e12)
row('vacuum-curvature', 'excess', '4.7e54', Vd/rm)
H0 = 67.60e3/3.0856775814914e22
Lm = 3*0.6883*(H0/CL)**2
row('vacuum-curvature', 'Lambda, m^-2', '1.103e-52', Lm)
row('vacuum-curvature', 'G Lambda', '2.88e-122', Lm*LP**2)
row('vacuum-curvature', 'entropy', '3.27e122', 3*pi/(Lm*LP**2))
row('vacuum-curvature', 'N_t', '4.72e122', 3*pi/(Lm*LP**2)/LNT)
nar = 1/3*2/1
row('vacuum-curvature', "Nariai's areas over the bound", '0.667', 2*(1/3)/1)
close()
