"""Secs. S28 and S29, Geodesics and gravitational waves: the classical tests, sprinkled clocks, the double
pulsar, black holes without gravitons.
"""
import math

from scipy import integrate, optimize

from ours import AL, CL, GN, HJ, LNT, LP, OWN, YEAR
from ledger import close, row


pi, ln = math.pi, math.log
SUN, ES = 1.32712440018e20, 3.986004418e14
AU = 1.495978707e11
AS = 180*3600/pi
cent = 100*YEAR
for v, p in ((0.1, '202.000'), (0.3, '24.222'), (0.6, '7.556'), (1, '4.000')):
    row('static-wave', f'bending at v={v}', p, 2*(1 + v*v)/v/v)
row('static-wave', "bending at the Sun's limb, arcsec", '1.751', 4*SUN/CL**2/6.957e8*AS)
a = 0.38709893*AU
e = 0.20563069
n = math.sqrt(SUN/a**3)
row('static-wave', 'Mercury, arcsec a century', '42.98', 6*pi*SUN/CL**2/a/(1 - e*e)*n*cent/2/pi*AS)
M = 4.30e6*SUN
Pb = 16.046*YEAR
a = (M*(Pb/2/pi)**2)**(1/3)
e = 0.8843
row('static-wave', 'S2, arcmin an orbit', '12.2', 6*pi*M/CL**2/a/(1 - e*e)*AS/60, within=1)
rL = 1.6*6.957e8
row('static-wave', 'signal to Saturn, us', '264', 4*SUN/CL**3*ln(4*AU*9.537*AU/rL**2)*1e6, within=1)
row('static-wave', 'shadow, micro-arcsec', '53', 2*math.sqrt(27)*M/CL**2/(8.28e3*3.0856775814914e16)*AS*1e6)
r = 7027.4e3
J = 5.86e33
mas = AS*1e3*YEAR
row('static-wave', 'geodetic, Gravity Probe B, mas a year', '6604', 1.5*ES**1.5/CL**2/r**2.5*mas, within=3)
fd = GN*J/(2*CL**2*r**3)*mas
row('static-wave', 'dragging', '40.8', fd, within=1)
row('static-wave', 'toward the guide star', '39.1', 40.8*math.cos(math.radians(16.8)))
nod = lambda a, e: 2*GN*J/(CL**2*a**3*(1 - e*e)**1.5)*mas
row('static-wave', 'nodes of LAGEOS and LARES-2', '61.4', nod(12.2700e6, 0.0044) + nod(12.2660e6, 0.0003),
    within=1)
m1, m2, e2, P2 = 1.338185, 1.248868, 0.087777023, 0.1022515592973*86400
T = SUN/CL**3
nb = 2*pi/P2
row('static-wave', 'pulsar B, degrees a year', '5.07', math.degrees(nb**(5/3)*T**(2/3)*m1*(4*m2
        + 3*m1)/(2*(m1 + m2)**(4/3))/(1 - e2*e2)*YEAR))
row('static-wave', 'satellite behind a far clock in one turn', '9.42', 3*pi)


# up from 1 to k in units of r, GM = 1: time and lag (1/r + v^2/2 integrated)
def throw(k):
    f = lambda u: 1/math.sqrt(2*(1/(1 + (k - 1)*(1 - u*u)) - 1/k))*2*(k - 1)*u
    g = lambda u: f(u)*(2/(1 + (k - 1)*(1 - u*u)) - 1/k)
    return 2*integrate.quad(f, 0, 1)[0], 2*integrate.quad(g, 0, 1)[0]


k = optimize.brentq(lambda k: throw(k)[0] - 2*pi, 1.5, 4)
row('static-wave', 'height of the throw', '2.23', k, within=1)
row('static-wave', 'thrown clock behind by', '4.25', throw(k)[1])
f = lambda r: 1 - 2/r
for r2, p in ((4, '1.2247'), (6, '1.4142'), (12, '1.5811'), (50, '1.6971')):
    row('clocks-light', f'shift from 3 to {r2}', p, math.sqrt(f(r2)/f(3)))
row('clocks-light', 'from 10 to 20', '1.0607', math.sqrt(f(20)/f(10)))
row('clocks-light', 'small field, 3 to 4', '1.0833', 1 + 1/3 - 1/4)
row('clocks-light', 'small field, 3 to 50', '1.3133', 1 + 1/3 - 1/50)
row('clocks-light', 'square root, 3 to 6', '1.1892', math.sqrt(math.sqrt(2)))
row('clocks-light', '3 to 12', '1.2574', math.sqrt(1.5811388))
row('clocks-light', 'ratio of the slopes', '1.80', 0.2504/0.1388)
row('clocks-light', 'its error', '0.12', 0.2504/0.1388*math.hypot(0.0078/0.2504, 0.0080/0.1388))
row('clocks-light', "Fermat's", '1.81', 0.2497/0.1377)
row('clocks-light', 'Einstein radius', '1.6', math.sqrt(4*0.08*8))
ME = 9.1093837139e-31
row('gem', 'light over gravity, 10^42', '4.16558', AL/OWN['alpha_G']/1e42)
row('gem', 'by the measured G, the mean of CODATA and NIST', '4.16565', AL*HJ*CL/6.674242e-11/ME**2/1e42)
row('gem', 'its error', '0.00009', 4.16565*2.2474e-5)
A1 = 4*LNT
row('classical-tests', 'side of a bit, Planck lengths', '1.67', math.sqrt(A1))
row('classical-tests', 'side of a bit, m', '2.69e-35', math.sqrt(A1)*LP)
La = 1.103e-52
aL = CL**2*math.sqrt(La/3)
a0 = 1.2e-10
row('classical-tests', 'acceleration of Lambda', '5.4e-10', aL)
row('classical-tests', 'against 2 pi a0', '28%', 1 - aL/2/pi/a0)
for Ms, p in ((1e11, '1.1e-15'), (1.5, '4e-21')):
    row('classical-tests', f'term of Lambda at {Ms:g} suns', p, La*CL**2/3*math.sqrt(Ms*SUN/a0))
row('classical-tests', 'pull toward the mean', '5.3e-18', GN*0.5e-14/250e-6**2)
# Sec. S29 (Gravitational waves)
row('waves-energy', 'far zone, m', '1e26', La**(-0.5), within=0.6)
fe = (1 + 73/24*e2**2 + 37/96*e2**4)/(1 - e2**2)**3.5
pd = -192*pi/5*T**(5/3)*nb**(5/3)*fe*m1*m2/(m1 + m2)**(1/3)
row('waves-energy', 'decay of the double pulsar, 10^-12', '-1.24781', pd*1e12, within=2)
Ms = SUN/GN
ab = (SUN*(m1 + m2)/nb**2)**(1/3)
K = GN*m1*m2*Ms**2/2/ab
row('waves-energy', 'power, W', '2.4e25', -K*2/3*pd/P2)
row('waves-energy', 'kinetic energy, J', '2.5e41', K)
row('waves-energy', "the geometry's entry, J", '-5.0e41', -2*K)
H1 = 1e5/3.0856775814914e22
row('waves-energy', 'background of the pulsars', '4e-9', 2*pi**2/3*(1/YEAR)**2*2.4e-15**2/H1**2)
row('waves-energy', 'waves of the perturbations', '2e-22', 4.18e-5*2.134e-9**2)
s0, s5, s1, s2 = 7.44e-5, 8.18e-5, 3.364e-5, 3.84e-6
tot = 2*s5 + s1 + s2
row('holes-no-gravitons', "Page's total", '2.01e-4', tot)
for x, p in ((2*s5, '81.4'), (s1, '16.7'), (s2, '1.9')):
    row('holes-no-gravitons', 'share, percent', p, 100*x/tot)
row('holes-no-gravitons', 'with gravitons', '3.748e-5', s1 + s2)
life = lambda q: GN**2*Ms**3/(3*HJ*CL**4)/q/YEAR
row('holes-no-gravitons', 'life of a solar mass, years', '1.29e67', life(s1))
row('holes-no-gravitons', 'with gravitons', '1.16e67', life(3.748e-5))
al = 4*s0 + 45*s5 + 12*s1
row('holes-no-gravitons', 'every particle', '4.4e-3', al)
row('holes-no-gravitons', 'gravitons would add', '0.09%', s2/al)
row('holes-no-gravitons', 'longer', '11%', 3.748/3.364 - 1)
Th = lambda M: HJ*CL**3/(8*pi*GN*M*Ms)/1.380649e-23
Pw = s1*HJ*CL**6/GN**2/Ms**2
row('holes-no-gravitons', 'bits a second, a solar mass', '248', Pw/(1.380649e-23*Th(1)*LNT), within=8,
    note='power over T ln2')
q = 107.5*s1 + 13.35*s5
g = 26380*s2
row('holes-no-gravitons', 'photon and one neutrino near the greatest spin', '4.7e-3', q)
row('holes-no-gravitons', 'gravitons there', '0.101', g)
row('holes-no-gravitons', 'their share', '96%', g/(g + q))
row('holes-no-gravitons', 'less by a factor', '22', (g + q)/q, within=1)
row('holes-no-gravitons', 'their share without spin', '10%', s2/(s1 + s2))
row('clicks', 'one quantum of the bar, J', '7e-32', 2*pi*100*HJ)
row('clicks', 'noise in strain', '3e-42', math.sqrt(4*GN*HJ*2*pi*100/CL**5))
row('clicks', 'chance of one quantum', '37%', 1/math.e)
close()
