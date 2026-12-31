"""Secs. S4 (Measurement) and S5 (Entropy). The neutrinos' chi-squared is in s11_neutrino_alternatives.py."""
import itertools
from math import exp, log, pi, sqrt

from ledger import close, row, same
from ours import ALPHA, chain, MUON, PROTON
from rules import alpha_inv, MEAS, O, P


s = MEAS['mu'][1]
mu0 = MEAS['mu'][0]
lead = (963/67)**2
weak = O['mu']/MUON
pull = lambda m: (m*weak - mu0)/s
row('sec:s-known', 'ways of each direction of the junction', '957', 2871/3)
row('record-principle-proofs', 'both copies keep their branch, joined', '0.4709', (0.97**2 + 0.03**2)/2)
row('record-principle-proofs', "the state's", '0.9409', 0.97**2)
row('record-instances', 'm_p/m_e with the records tied, in errors', '2.3e4',
    (PROTON*(1 + ALPHA**3) - 1836.1526734241)/3.13e-8)
row('one-rule-principles', 'the holonomy lost once', '2.3e4',
    (PROTON*(1 + ALPHA**3) - 1836.1526734241)/3.13e-8)
row('charge-one-exchange', 'the muon with the photon alone (errors)', '-275', pull(lead*exp(3*ALPHA/8/pi)))
a = lambda k: ALPHA/(1 - chain.electron_pairs(k))
row('charge-one-exchange', 'the charge at 2 m_mu', '43', pull(lead*exp(3*a(2*MUON)/8/pi)))
row('charge-one-exchange', 'the charge at m_mu/2', '-42', pull(lead*exp(3*a(MUON/2)/8/pi)))
row('fixed-unfixed', '1/alpha(0) with the closed letters', '205.6',
    alpha_inv({1: 79, 2: 48, 3: 42, 6: 3}, 36**3))
row('fixed-unfixed', 'the trace alone out', '199.8', alpha_inv({1: 79, 2: 48, 3: 42, 6: 3}, 35*36**2))
row('fixed-unfixed', 'the six ways of the link', '34.3', alpha_inv({1: 79, 2: 48, 3: 42, 6: 3}, 6*36**2))
row('fixed-unfixed', 'm_p/m_e with eight ways on the string', '1450.8', (8*319/67)**2)
row('fixed-unfixed', 'm_mu/m_e with eight on each core link', '213.9', (104*9/64)**2)
row('fixed-unfixed', 'in place of', '206.6', lead)
row('records-operators', 'the count of m_p/m_e (ppm high)', '18', ((2871/67)**2/PROTON - 1)*1e6)
row('records-operators', 'the proton with the events (errors)', '0.4', (PROTON - 1836.1526734241)/3.13e-8)
row('records-operators', 'kappa as it enters', '0.1021', P.kappa)
row('records-operators', 'sin^2 theta_13', '0.0226', O['s13'])
row('records-operators', 'delta', '264', O['delta'])
row('records-relation', 'h(1/3) in nats', '0.6365', -(log(1/3)/3 + 2/3*log(2/3)))
row('records-across-dimensions', 'kappa from the corners over 11/108', '1.0000', (1 - 1/12)/9*108/11)
row('ring-where-records-lie', 'the weight as an amplitude', '0.31', sqrt(8/81))
row('ring-where-records-lie', '(8/81)/(sqrt2 sin theta_W)', '0.1021', 8/81/sqrt(2*float(P.at_Ma[2])))
# the handedness of a ring
lab = [(x, z) for x in range(3) for z in range(3)]
sym = lambda a, b: (a[0]*b[1] - a[1]*b[0])%3
add = lambda a, b, t=1: ((a[0] + t*b[0])%3, (a[1] + t*b[1])%3)
prob = {}
for T in lab:
    us = [u for u in lab if T == (0, 0) or sym(u, T) == 1]
    for x in lab:
        for u in us:
            b = add(x, u)
            d = add(add(T, x, -1), b, -1)
            prob[x, b, d] = prob.get((x, b, d), 0) + 1/9/9/len(us)


def H(idx):
    q = {}
    for k, v in prob.items():
        kk = tuple(k[i] for i in idx)
        q[kk] = q.get(kk, 0) + v
    return -sum(v*log(v)/log(2) for v in q.values())


row('ring-where-records-lie', 'bits that any two labels share', '0.11', H([0]) + H([1]) - H([0, 1]))
row('ring-where-records-lie', 'bits of all three', '1.41', 3*H([0]) - H([0, 1, 2]))
pc = {}
steps = {0: 0, 1: 0, 2: 0}
for x, y, z in itertools.product(lab, repeat=3):
    if add(add(x, y), z) != (0, 0):
        steps[(sym(x, y) + sym(y, z) + sym(z, x))%3] += 1
same('one-hand', 'open triples that step forward, back, neither', (216, 216, 216),
     (steps[1], steps[2], steps[0]))
same('ring-where-records-lie', 'letters that go one way alone', 432, steps[1] + steps[2])
row('ring-where-records-lie', 'one measurement distinguishes a third of a turn from none (in 100)', '93',
    50*(1 + sqrt(1 - 0.25)))
row('records-complete', 'trace distance at an overlap of 1/12', '0.866', sqrt(3)/2)
row('records-complete', 'overlap of the nine outcomes', '0.083', 1/12)
e = 3*ALPHA/2/pi*100
row('records-scale', 'a cutoff at twice the pole (%)', '0.24', e*log(2))
row('records-scale', 'at 2 pi times the pole (%)', '0.64', e*log(2*pi))
row('records-scale', 'where a body costs one bit', '9.1', 2*pi/log(2))
row('records-scale', 'the muon then (%)', '0.77', e*log(2*pi/log(2)))
row('which-locality', 'the chance with the outcome known', '0.854', (1 + 1/sqrt(2))/2)
row('qt-from-pairs', '6 sqrt2', '8.485', 6*sqrt(2))
close()
