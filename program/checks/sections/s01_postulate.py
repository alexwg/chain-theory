"""Sec. S1 (Postulate): the typed numbers that a count, a formula, or a small sum gives."""
import itertools
from math import log, pi, sqrt

from ledger import close, row, same
from ours import PROTON
from rules import alpha_inv, MEAS, MU_E, P, ways


e, h = ways(lambda a, b: a*b)
L = [e, e + h, e + 2*h]
same('count-beside-chance', 'first powers of the leptons', (67, 963, 3969), (L[0], 9*L[1], 27*L[2]))
same('count-beside-chance', 'first powers of the quarks', (85, 1125, 4455),
     (e + 18, 9*(e + h + 18), 27*(e + 2*h + 18)))
# p:tie-network, the triples of labels on the ring; a label is a displacement of a qutrit
lab = list(itertools.product(range(3), repeat=2))
n0 = n2 = 0
for a, b, d in itertools.product(lab, repeat=3):
    x, z = (a[0] + b[0] + d[0])%3, (a[1] + b[1] + d[1])%3
    n0 += (x, z) != (0, 0)
same('tie-network', 'triples with a holonomy that is not trivial', 648, n0)
row('tie-network', 'kappa of the ring: 648/729 x 1/9 over 8/81', '1', 648/729/9/(8/81))
row('tie-network', 'kappa of the square: 486/729 x 1/9 over 2/27', '1', 486/729/9/(2/27))
# p:closed-lines
t3, t2 = 3 - 1, -2 - 1
same('closed-lines', 'two colors at one qutrit', 6, 3**2 - 3)
same('closed-lines', 'at a ququart', 12, 4**2 - 4)
same('closed-lines', 'connected part', 24, (9 - 1)*(4 - 1))
tr = t3*t3 + 2*2*t3*t2 + t2*t2 + t2
same('closed-lines', 'trace of the reversal over the records', -14, tr)
same('closed-lines', 'records that stay', 79, (172 + tr)//2)
# p:count-beside-chance, other ways to count
R = lambda m, el: (m/el)**2
row('count-beside-chance', 'm_mu/m_e with two ways a hub', '40.8', R(107*4, 67))
row('count-beside-chance', 'with five ways a hub (some 1600)', '1600', R(107*25, 67), some=0.01)
row('count-beside-chance', 'the hubs three, parts in 10^9', '6',
    max(MEAS['mu'][1], abs(MU_E - MEAS['mu'][0]))/MEAS['mu'][0]/4*1e9)
pe = 9**3*12*8**3*4
ph = 12*8**3*4
row('count-beside-chance', "ways multiplied on the electron's network", '1.8e7', pe)
row('count-beside-chance', 'm_mu/m_e then', '4.9e10', R(pe*ph*9, pe))
rt = lambda a, b: sqrt(a*b)
re_, rh = ways(rt)
row('count-beside-chance', 'square of the sum of roots', '527', re_**2)
row('count-beside-chance', 'm_mu/m_e then', '541', R((re_ + rh)**2*9, re_**2))
row('count-beside-chance', 'labels not among the ways', '2.55', R(107, 67))
row('count-beside-chance', 'labels added to the ways', '2.84', R(113, 67))
row('count-beside-chance', 'labels once in a mass', '23.0', 9*R(107, 67))
row('count-beside-chance', 'm_tau/m_e then', '130', 27*R(147, 67))
row('count-beside-chance', 'the electron hub three as well', '23.0', R(963, 201))
row('count-beside-chance', 'm_tau/m_e then', '390', R(3969, 201))
row('count-beside-chance', 'each hub two', '40.8', R(107*4, 67))
row('count-beside-chance', 'four directions', '653', R(107*16, 67))
b3, b1, b2 = 7/(2*pi), 5/3*4.1/(2*pi), 19/6/(2*pi)
a0 = AINV_MA = float(P.at_Ma[0])
f = a0/2 - a0/sqrt(6)
s = b3 + (b1 - b2)/sqrt(6)
row('count-beside-chance', "Newton's constant too large, ln10 (some 10^6)", '6', 2*abs(f/s)/log(10), some=0.1)
row('count-beside-chance', '1/alpha(0) with the first gain alone', '151.8', alpha_inv({1: 127, 3: 45}))
row('count-beside-chance', 'with the second alone', '161.1', alpha_inv({1: 121, 2: 51}))
r2 = lambda a, b: min(a, b)**2
e2, h2 = ways(r2)
same('count-beside-chance', 'ways by r^2', (52, 693, 2754), (e2, 9*(e2 + h2), 27*(e2 + 2*h2)))
row('count-beside-chance', 'm_mu/m_e by r^2', '178', R(9*(e2 + h2), e2)*MU_E/R(963, 67))
e1, h1 = ways(min)
row('count-beside-chance', 'm_mu/m_e by strands', '195', R(9*(e1 + h1), e1)*MU_E/R(963, 67))
row('count-beside-chance', 'bits on the larger side', '1.58', log(3)/log(2))
w16 = {1: 3 + 18 + 3, 2: 18, 3: 6 + 6, 6: 3}
row('count-beside-chance', '1/alpha(0) by the 16 operators of the pair', '79', alpha_inv(w16, 16*16*24))
# p:thirty
one = lambda x: x
row('thirty', 'errors by which 1836.153387 is high', '2.3e4', (1836.153387 - 1836.1526734241)/3.13e-8)
base = (2871/67)**2
row('thirty', 'm_p/m_e as counted lies high (18 ppm)', '18', (base/PROTON - 1)*1e6)
close()
