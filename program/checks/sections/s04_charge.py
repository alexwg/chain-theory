"""Sec. S4 (Measurement): the scale and the charge of the muon's one exchange, in the errors of the experiment
(p:charge-one-exchange, p:agreement).
"""
from math import exp, log, pi

from scipy.integrate import quad

from ledger import close, row
from ours import ALPHA, chain, MUON, PROTON
from rules import MEAS, O


s, mu0, lead = MEAS['mu'][1], MEAS['mu'][0], (963/67)**2
weak = O['mu']/MUON
pull = lambda m: (m*weak - mu0)/s
A3 = ALPHA/(3*pi)


# d: the share of the pairs in the charge
def m_of(d):
    return lead*exp(3*ALPHA/(1 - d)/8/pi)


E0 = chain.electron_pairs(MUON)
row('charge-one-exchange', 'our own partition (errors)', '0.5', pull(m_of(E0)))
m1 = A3*chain.spacelike(MUON, MUON)
row('charge-one-exchange', "the muon's pairs by the spacelike profile (ppm)", '0.124',
    (m_of(E0 + m1)/m_of(E0) - 1)*1e6)
D = 12*pi**2*A3*chain.pub.hvp_form(MUON*(chain.P.mN_t0/PROTON)) if hasattr(chain.pub, 'hvp_form') else 0
row('charge-one-exchange', "the hadrons' pairs by the spacelike profile (ppm)", '0.089',
    (m_of(E0 + D)/m_of(E0) - 1)*1e6, some=0.05)
row('charge-one-exchange', 'the spacelike charge at the pole (errors)', '+10.1', pull(m_of(E0 + m1 + D)),
    some=0.02, note='as above')
x = log(m_of(E0)*weak/lead)
row('agreement', 'one jump of the count (errors low)', '17', -pull(lead*(1 + x)/weak))
row('agreement', 'one jump at each measurement', '8', -pull(lead*(1 + x/2)**2/weak))
row('charge-one-exchange', "the scale up to which the electron's pairs give MS-bar's charge (m_mu)", '2.30',
    exp(5/6))
row('charge-one-exchange', 'the charge of MS-bar at the pole (errors)', '+52',
    pull(m_of(chain.electron_pairs(MUON*exp(5/6)))))
W = lambda l: chain.kernel(exp(2*l)/MUON**2)
L = log(MUON)
sp = lambda l: chain.spacelike(exp(l), 1.0)
f = lambda l: (W(l) - (l > L))*sp(l)
# the second order, over (alpha/pi)^2
J = (sum(quad(f, a, b, limit=400)[0] for a, b in ((-9, -3), (-3, 0), (0, 2), (2, L - 1), (L - 1, L), (L, L + 1),
                                                  (L + 1, L + 4), (L + 4, L + 9))) - sp(L)/4)/2
row('charge-one-exchange', 'followed photon by photon, the second order (errors)', '-211', J*(ALPHA/pi)**2*mu0/s
    + pull(m_of(E0)))
row('agreement', 'the same', '-211', J*(ALPHA/pi)**2*mu0/s + pull(m_of(E0)))
row('charge-one-exchange', "the electron's pairs below the pole against their polarization (alpha/pi, 5e-5)",
    '5e-5', abs(chain.pairs_below(MUON, 1.0) - A3*chain.spacelike(MUON, 1.0))/(ALPHA/pi))
# a loop at timelike q^2 = q2 m^2, over alpha/3 pi
pol = lambda q2: 6*quad(lambda x: x*(1 - x)*log(1 - x*(1 - x)*q2), 0, 1)[0]
tl = pull(m_of(E0 + A3*pol(1.0) - D))
row('charge-one-exchange', 'the charge at timelike q^2 = m_mu^2 (errors)', '-10.7', tl, some=0.05,
    note="the hadrons' part as above")
row('charge-one-exchange', 'the mean of the two', '-0.3', (tl + pull(m_of(E0 + m1 + D)))/2, some=0.5,
    note='the same')
close()
