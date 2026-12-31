"""Sec. S27, Gravity: the area law's numbers, the records' links, the alternatives to the bit as the scale of a swap,
falling, masses in superposition.
"""
import math

from scipy import integrate, special

from ours import AINV, AL, CL, CLOSED, EV, GEV, GN, HBAR, HJ, KB, LNT, LP, MEEV, MP, our, OWN
from ledger import close, row


pi, ln = math.pi, math.log
# the area of a bit, m^2, at the measured G
A1 = 4*LNT*LP**2
Mbit = OWN['Ma']*GEV
EVJ = EV
ME = 9.1093837139e-31
MN = 1.67492750056e-27
rs = lambda m: 2*GN*m/CL**2
aB = HBAR*CL/(AL*MEEV)
row('acts-curvature-formed-later', 'curvature on a tick at a Bohr radius from an electron', '6.61e-96',
    rs(ME)*A1/aB**3)
row('acts-curvature-formed-later', 'the same at Gravity Probe B', '1.85e-92', rs(5.9722e24)*A1/7027.4e3**3)
row('history-acts-spin-foam', 'gamma = ln2/(pi sqrt3)', '0.1274', LNT/pi/math.sqrt(3))
# p:area-law-field-equation
q = 0.25
S0 = -math.log2(1 - q) + 2*q/(1 - q)
row('area-law-field-equation', 'one quantum in the mode, more bits shared', '0.92', 2 - S0)
rb = 86.909*1.66053907e-27
bits = 2*pi*rb*CL*0.54/HJ/LNT
row('area-law-field-equation', 'rubidium in two places, difference, bits', '1.0e18', bits/2)
row('boundary-centre-record', 'rubidium at half a meter, bits', '2e18', bits)
row('area-law-field-equation', 'G at fixed radius', '0.6', 4/15/(4/9))
row('area-law-field-equation', 'induced term of one scalar, sharp cutoff', '0.010', 1/(192*pi**2)/(4*LNT/16/pi))
b = pi/3
I = [special.gamma((k + 1)/4)/4*b**(-(k + 1)/4) for k in range(9)]


# integral of (s+t)^n exp(-(pi/3)(s^4+t^4))
def mom(n):
    return sum(math.comb(n, k)*I[k]*I[n - k] for k in range(n + 1))


c = pi/2*mom(4)
n3 = 4*pi/3*mom(3)
t2 = mom(6)/3/mom(4)
row('area-law-field-equation', 'links severed for each unit of area, c', '2.727', c)
row('area-law-field-equation', 'density of the records', '0.1345', c**(-2))
row('area-law-field-equation', 'pairs in a square meter', '1.4e69', 1/A1)
row('area-law-field-equation', 'their spread, 10^35', '1e35', math.sqrt(8.5/A1))
row('size', "mean square of a link's interval, over a bit", '2.35', t2*c)
# G from color; a swap at the length^2 x a gives G/x
GC = 1.064
Vol = n3**(-2/3)*c
for p, v, w in (('0.39', GC/c, 'the spacing'), ('0.45', GC/(t2*c), "a link's interval"),
                ('1.14', GC/Vol, 'one link to a volume'), ('13.4', GC*4*pi, 'the area 4 pi T'),
                ('0.60', 0.5597*GC, 'the strip (its ratio as printed)'),
                ('1.11', GC*pi/3, 'the area that a closed line winds round')):
    row('size', f'G with {w}', p, v)
row('size', 'G with 1/4pi of a chain in the cube', '13.4', GC*4*pi)
row('size', "G with a sphere's radius for a swap", '13.4', GC*4*pi)
row('size', 'G with two bits', '0.53', GC/2)
row('area-law-field-equation', "G with the molecules' count", '6.1', GC*10/math.sqrt(3))
row('tick-share', 'G by color, errors of the measurement', '2910', (GC - 1)/2.2025e-5, within=10)
row('size', "neutrinos' step at 4 pi swaps", '3.5', math.sqrt(4*pi))
row('size', 'bits to a swap by the data', '0.996', (1.067/1.069)**2)
row('size', 'chains in a cube at most', '0.27', math.sqrt(2)/3**1.5)
row('size', '1/e', '0.37', 1/math.e)
row('size', '1/alpha for two passes', '68.5', AINV/2)
row('size', 'links sqrt3 long', '0.87', math.sqrt(3)/2)
row('size', 'ends sqrt3 apart', '0.58', 1/math.sqrt(3))
# p:any-matter
g = lambda x0: 2*pi*integrate.quad(lambda x: x*math.exp(-(x - x0)**2)/math.sqrt(pi), 0, 30)[0]
row('any-matter', 'surprisal of one lump, nats', '1.8', g(0))
row('any-matter', 'surprisal of two lumps', '12.6', (g(4) + g(-4))/2)
r = lambda xi: 2/pi*math.exp(-0.5/xi)*special.ellipk(1 - math.exp(-2/xi))
for xi, p in ((5.5, '0.9979'), (10.5, '0.9994'), (20.5, '0.99985')):
    row('any-matter', f'rate on cells, xi={xi}', p, r(xi))
row('count-chance', 'ties that end after one link', '0.941', r(1.0), within=3, note='the range of one link')
# p:count-chance
p = AL
row('count-chance', 'uneven ways after a passage of light', '545', (1 - 0.75*p)/(0.25*p))
row('count-chance', 'share at a TeV', '1e-32', (1e3/Mbit)**2, within=1)
row('count-chance', 'bits shared by a mode', '2.16', 2*S0)
row('count-chance', 'pairs that it severs', '0.67', 2*q/(1 - q))
row('count-chance', 'one link of rank three', '1.585', math.log2(3))
row('count-chance', 'two patches', '3.170', math.log2(9))
row('count-chance', 'split of nine', '2.6667', 3*8/9)
row('count-chance', 'G with the pattern counted, h = 1.55', '0.4', 1/2.55)
row('count-chance', 'relic paid by the plasma', '0.992', math.exp(-CLOSED['relic']/CLOSED['T_end']))
row('count-chance', 'once in', '535', math.exp(2*pi), within=1)
row('count-chance', 'G m_e^2 at least', '1.7518e-45', math.exp(35 - (1 - AL**3)**2/AL)/4/LNT)
row('count-chance', 'G Lambda at least', '2.840e-122', CLOSED['G_Lambda'])
row('count-chance', 'k by the splittings', '1.001', 1/(2.5094/(OWN['nu']['D31']*MEEV**2*1e3)), within=1.1)
row('count-chance', 'k by the measured G', '0.99999', 6.674242/our('G'))
# H^2 = Lambda/3 with Lambda = GL/G, G = 1/(4 ln2 Ma^2)
Hinf = math.sqrt(CLOSED['G_Lambda']*4*LNT/3)*OWN['Ma']
row('count-chance', 'pairs that an electron takes', '3.9e39', 2*pi/Hinf/LNT)
row('count-chance', 'bits at 1/m', '9.1', 2*pi/LNT)
row('count-chance', 'bits of a passage', '7.1', math.log2(AINV))
row('count-chance', 'light finds nothing in a proton', '0.110', 2*AL*ln(MP))
# p:falling
Re, Me, Rs = 6.371e6, 5.9722e24, 6.957e8
ly = 9.4607e15
AU = 1.495978707e11
row('falling', 'where rays meet behind the Earth, ly', '0.24', Re**2/(2*rs(Me))/ly)
row('falling', 'behind the Sun, AU', '550', Rs**2/(2*rs(1.98841e30))/AU, within=5)
row('falling', 'shear, share of the loss after a second', '7e-8', rs(Me)*CL/Re**2)
f0 = 2*pi/(4*LNT)*MP/OWN['Ma']
tb = HBAR/(Mbit*1e9)
row('falling', 'cells that a proton takes in a bit time', '3e-19', f0)
row('falling', 'its first whole cell, s', '2e-34', tb/math.sqrt(f0))
h = math.sqrt(2*GN*Me/Re**3)
row('flows', 'a cell splits inside the Earth, s', '190', 1/(3*h), within=5)
row('flows', 'just outside, s', '380', 1/(1.5*h), within=5)
# p:tick-share, closings on ticks alone: 4 pi f/H^2 e^{-dS} = 12, dS = 2 pi m_X/H
W = lambda f: float(-2*special.lambertw(-math.sqrt(12*pi/4/f)*CLOSED['relic'], -1).real)
S1 = W(1.0)
row('tick-share', "a relic's entropy", '30.23', S1)


def dm(f):
    # e^{-dS} units of mass a horizon, H^3 horizons to a volume, T^3 as H^1.5
    d = W(f)
    return math.exp(S1 - d)*(S1/d)**1.5


for f, p in ((1/3, '3.4'), (3/5, '1.8')):
    row('tick-share', f'dark matter if closings take ticks alone, share {f:.2f}', p, dm(f))
row('tick-share', 'share of spokes on two qubits', '0.667', 2/3)
row('tick-share', 'on four', '0.4', 2/5)
row('size', 'a radian for a cycle, power of ten', '100', 2*AINV*(1 - 1/2/pi)/ln(10))
row('size', 'a wave to each e-fold of area, power of ten', '63', 2*math.log10(67) + AINV/ln(10))
row('size', 'bits of the horizon of the end', '1.6e14', 4*pi/CLOSED['H_end']**2)
row('size', "bits of a relic's sphere", '7e12', 4*pi/CLOSED['relic']**2)
row('size', 'nothing found at the final horizon, power of ten', '-125',
    math.log10(AL) - CLOSED['log2_Nt']*math.log10(2), within=1)
row('size', 'one outcome more', '136.036', AINV - 1)
row('size', "mean of the neutral networks' counts, masses", '2.55', (107/67)**2)
row('size', 'the most', '4.81', (147/67)**2)
al_ = OWN['inv_alpha_Ma']
sh = 0.5 - OWN['s2_Ma']
row('size', 'weak angle with two ends', '0.205', OWN['s2'] - sh*al_/OWN['inv5'], within=1)
row('size', "neutrinos' scale with a step of a recorded length, meV", '34', OWN['lam_nu']*MEEV*1e3*4/pi,
    note='4/pi: a square step severs so many of straight ones')
row('size', 'quarks at half the strength of the slot', '36%', 2**(4/9) - 1)
# frames, spin, and the tests
ec = lambda m: 2*m**2*CL**4/(3*pi*GN*HJ**2)*1e-3
row('lineups-spin-connection', 'Einstein and Cartan, neutrons, g/cm^3', '6.48e54', ec(MN))
row('lineups-spin-connection', 'electrons', '1.9e48', ec(ME))
row('lineups-spin-connection', 'at nuclear density', '3.6e-41', 2.3e14/ec(MN), note='2.3e14 g/cm^3')
m = [x*MEEV for x in OWN['nu']['m']]
row('quantum-corrections', 'wavelength of the lightest neutrino, mm', '0.39', HBAR*CL/m[0]*1e3)
row('quantum-corrections', 'of the next, um', '23', HBAR*CL/m[1]*1e6)
row('quantum-corrections', "at a meter, of Newton's", '2e-71', 4/15/pi*LP**2)
row('superposed-masses', 'pull toward the mean, m/s^2', '5.3e-18', GN*0.5e-14/250e-6**2)
Rd = (3e-14/4/pi/3510)**(1/3)
row('coherent-carrier', 'field energy that falls at a jump, eV', '1.4e-14',
    (0.3*GN*1e-28/Rd - GN*0.25e-28/250e-6)/EV, note='balls of diamond')
aT = CLOSED['T_end']*Mbit/(2.72548*KB*1e-9)*(106.75/3.909)**(1/3)
row('coherent-carrier', 'horizon of a closing today, m', '1.5', 1/CLOSED['H_end']*A1**0.5*aT)
q2 = 4*CLOSED['log2_Nt']
row('kept-for-sure', 'photons for one in N_t^4, one bit each', '1.6e3', q2)
fl = 1.5205e15*293**3
row('kept-for-sure', 'time for them, a square centimeter, s', '4e-16', q2/(fl*1e-4))
row('kept-for-sure', '1/N_t', '2e-123', 2**(-CLOSED['log2_Nt']))
row('kept-for-sure', 'one in N_t for each', '0.39', 1 - math.exp(-0.5))
row('kept-for-sure', 'photons at a hundredth of a kelvin in an hour', '1e13', 1.5205e15*1e-6*6*3600, within=2.5)
row('coherent-carrier', 'strain of a kilogram at a meter', '1e-27', rs(1), within=1)
close()
