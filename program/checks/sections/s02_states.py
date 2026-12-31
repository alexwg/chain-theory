"""Secs. S2 (States) and S3 (Events)."""
from math import log, pi, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize

from ledger import close, row, same
from ours import AINV
from rules import alpha_inv, MU_E, O


R = lambda m, e: (m/e)**2
lead = (963/67)**2
cloud = MU_E/lead
same('sec:s-observables', 'orders of the monomial groups', (32, 384), (2*4**2, 6*4**3))
row('composites-reads-fix', 'm_p/m_e without the nine ways of the string', '22.7', (319/67)**2)
same('composites-reads-fix', 'the electron with a hub label', 201, 67*3)
row('composites-reads-fix', 'm_mu/m_e then', '23', R(963, 201))
row('composites-reads-fix', 'm_mu/m_e by 873 and 56', '243', R(873, 56))
# p:where-cap-sits, the five pairs of a (3,3) link whose shift or phase is zero
w = np.exp(2j*pi/3)


def bell(m, k, d=3):
    v = np.zeros(d*d, complex)
    for l in range(d):
        v[l*d + (l + m)%d] = np.exp(2j*pi*k*l/d)/sqrt(d)
    return v


P5 = sum(np.outer(bell(m, k), bell(m, k).conj()) for m in range(3) for k in range(3) if m*k == 0)
rho = P5/5
T = rho.reshape(3, 3, 3, 3)
ev = np.linalg.eigvalsh(T.transpose(0, 3, 2, 1).reshape(9, 9))
want = sorted([1/15, (2 - sqrt(3))/15, (2 + sqrt(3))/15])
got = sorted(set(np.round(ev, 9)))
same('certainty-ends', 'eigenvalues of the partial transpose of the average', [round(x, 9) for x in want],
     [float(x) for x in got])
row('certainty-ends', 'realigned norm over 17/15', '1.0000', np.linalg.svd(T.transpose(0, 2, 1, 3).reshape(9,
        9), compute_uv=False).sum()/(17/15))
row('where-cap-sits', 'mutual information of the five pairs (bits)', '0.85', 2*log(3)/log(2) - log(5)/log(2))
row('where-cap-sits', 'bits of a full pair at the in-leg', '1.58', log(3)/log(2))


def chance(x):
    a, b = [np.array(x[i:i + 3]) + 1j*np.array(x[i + 3:i + 6]) for i in (0, 6)]
    a, b = a/np.linalg.norm(a), b/np.linalg.norm(b)
    v = np.kron(a, b)
    return float((v.conj()@P5@v).real)


rng = np.random.default_rng(1)
row('why-dark-undistillable', 'least chance of the five on unjoined ends', '0.2',
    min(minimize(chance, rng.normal(size=12), method='BFGS').fun for _ in range(40)))
hs = 2/7*np.outer(bell(0, 0), bell(0, 0).conj()) + sum(np.outer(bell(1, k), bell(1, k).conj())/6
        + np.outer(bell(2, k), bell(2, k).conj())/14 for k in range(3))
p = lambda m, k: float((bell(m, k).conj()@hs@bell(m, k)).real)
row('why-dark-undistillable', 'trace of the state', '1', np.trace(hs).real)
row('why-dark-undistillable', "Choi's combination over -1/14", '1.000',
    (-p(0, 0) + 2*(p(0, 1) + p(0, 2)) + sum(p(2, k) for k in range(3)))*-14)
u16 = 16*36**2 - 16
row('where-cap-sits', 'v with the 16 operators of the pair (GeV)', '49', (u16/46640)**2*O['v'])
w16 = {1: 24, 2: 18, 3: 12, 6: 3}
row('where-cap-sits', '1/alpha(0) then', '79', alpha_inv(w16, 16*16*24))
row('where-cap-sits', 'one way on every qubit link', '177', R((107 - 8)*9, 67))
row('where-cap-sits', 'the leg keeps four ways', '191', R((107 - 4)*9, 67))
row('where-cap-sits', 'recorded on a tick alone', '166', R(1017, 79))
row('where-cap-sits', "the pair's place", '207', lead)
same('where-cap-sits', 'ways if the place is left out', (52, 657, 2538), (52, 73*9, 94*27))
row('where-cap-sits', 'm_mu/m_e then', '160', R(657, 52))
row('valence-law-exclusion', '1/alpha(0) with six links', '1.9e6',
    alpha_inv({1: 79, 2: 48, 3: 42, 6: 3}, 36**2*24**4))
row('fermion-loop-causal-order', 'the constant 6<x(1-x)ln x(1-x)> over -5/3', '1.0000',
    6*quad(lambda x: x*(1 - x)*log(x*(1 - x)), 0, 1)[0]*-3/5)
same('relays', 'the electron with a relay at one dock', 73, 67 + 6)
same('relays', 'an out-leg settled by its leaf', (891, 3537, 20), ((107 - 8)*9, (147 - 16)*27, 36 - 16))
same('relays', 'measured at the one bare leg', (195, 927, 945, 3861),
     ((67 - 8 + 6)*3, (107 - 8 + 4)*9, (107 - 8 + 6)*9, (147 - 8 + 4)*27))
same('relays', 'two legs on one qubit', (63, 891, 3645, 32), (67 - 4, (107 - 8)*9, (147 - 12)*27, 36 - 4))
row('relays', 'm_mu/m_e then', '200', R(891, 63))
same('definitions-any-body', 'measures of the neutral networks', (79, 113, 151), (67 + 12, 107 + 6, 147 + 4))
# Sec. S3 (Events)
row('why-pairs', 'bits that two copies of a full site share', '1.585', log(3)/log(2))
row('act-penrose-crossing', '1/alpha(0)', '137.035999190', AINV)
same('composites-reads-fix', "without the ways that the measurements' outcomes exclude", (873, 3753),
     (9*(107 - 10), 27*(147 - 8)))
same('definitions-any-body', 'first powers', (67, 963, 3969, 85, 1125, 4455),
     (67, 9*107, 27*147, 85, 9*125, 27*165))
close()
