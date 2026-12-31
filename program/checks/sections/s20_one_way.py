"""Sec. S20, one way for every turn (lem:s-one-way-all): the steps of a letter round the three ends of a full qutrit,
from the state itself, and with one way for all of them, the signs of J and of the neutrinos' delta.
"""
from itertools import permutations

import numpy as np

from ledger import close, row, same
from theory import mixing, neutrinos
from theory.solution import Solution

W3 = np.exp(2j*np.pi/3)
X, Z = np.roll(np.eye(3), 1, axis=0).astype(complex), np.diag([1, W3, W3**2])
LETTERS = [np.linalg.matrix_power(X, a)@np.linalg.matrix_power(Z, b) for a in range(3) for b in range(3) if a or b]
IN, OUT, LEG = 0, 1, 2  # the ends of a corner in the order of the ring: where a letter comes in, goes out, the leg
RELAY = -1              # a letter that passes a relay, the singlet of a qubit pair, changes its sign

full = np.zeros((3, 3, 3), complex)  # the state of the full qutrit, epsilon
for order in permutations(range(3)):
    full[order] = np.linalg.det(np.eye(3)[list(order)])/np.sqrt(6)


def at(letter, end, state):
    """a letter at one end of the state."""
    return np.moveaxis(np.tensordot(letter, state, axes=(1, end)), 0, end)


def one_way(state, way):
    """the part of a state on which a step from each end to the next has the phase of this way."""
    on = lambda t: np.transpose(t, (2, 0, 1))  # what stands at one end now stands at the next
    return (state + W3**-way*on(state) + W3**way*on(on(state)))/3


def step(start, end, way):
    """the phase of a letter that comes in at one end and goes out at another, in degrees, the same for all eight."""
    found = [np.vdot(at(letter, end, full), one_way(at(letter, start, full), way)) for letter in LETTERS]
    assert np.ptp([(z/found[0]).real for z in found]) < 1e-9
    return np.degrees(np.angle(found[0]))


wrap = lambda angle: (angle + 180) % 360 - 180
way = next(q for q in (1, -1) if step(IN, OUT, q) > 0)  # the way for which a step from in to out is +120 degrees
place = 'one-rule-phases'
row(place, 'the step from in to out', '120', step(IN, OUT, way))
hub = wrap(step(LEG, OUT, way) + 180)  # the letter comes in by the leg and goes on to the end that goes out
label = step(IN, OUT, way)             # at the label it comes in by one end and goes out by the next
row(place, 'the step where a hub is shed, with the relay', '60', hub)
both = lambda angle: np.degrees(np.angle(1 + np.exp(1j*np.radians(angle))))  # the sum of the two orders
row(place, 'the phase of the first step', '90', both(hub) + both(label))
row(place, 'the phase of the second step', '30', both(hub))
eta = wrap(step(IN, LEG, way) + step(LEG, OUT, way))  # from the weak dock's leg to the next leg along the links
row(place, "the neutrinos' eta", '120', eta)
row(place, 'the same with the other way', '-120', wrap(step(IN, LEG, -way) + step(LEG, OUT, -way)))

# the core ring, three full corners with a plain pair between each two and a turn on one link, seen from its three legs
eps = full*np.sqrt(6)
ring = lambda turn: np.einsum('arp,bjq,cqr,pj->abc', eps, eps, eps, turn)
flat = lambda states: np.linalg.matrix_rank(np.array([t.ravel() for t in states]), tol=1e-9)
share = lambda turn, q: (np.linalg.norm(one_way(ring(turn), q))/np.linalg.norm(ring(turn)))**2
alike = [np.array(m, complex) for m in ([[0, 1, 0], [1, 0, 0], [0, 0, 0]], [[0, 0, 1], [0, 0, 0], [1, 0, 0]],
         [[0, 0, 0], [0, 0, 1], [0, 1, 0]], np.diag([1, -1, 0]), np.diag([0, 1, -1]))]  # their own transposes
other = [np.triu(m) - np.tril(m) for m in alike[:3]]                                     # the negatives of theirs
place = 'turn-moved-on'
row(place, 'the part of the three that goes neither way', '0.833', share(other[0], 0))
same(place, 'the part of the five that goes neither way', 0, round(share(alike[0] + 2j*alike[3], 0), 12))
nine = [ring(m) for m in [np.eye(3), *alike, *other]]
turned = lambda u, states: [np.einsum('ai,bj,ck,ijk->abc', u, u, u, t) for t in states]
real = np.linalg.qr(np.random.default_rng(1).normal(size=(3, 3)))[0]
same(place, 'the nine states of the ring', 9, int(flat(nine)))
same(place, 'with those that a real rotation makes of them', 9, int(flat(nine + turned(real, nine))))
same(place, 'a complex change of basis leads out of the nine', True,
     int(flat(nine + turned(np.diag([1, 1j, -1j]), nine))) > 9)
eight = [one_way(ring(m), way) for m in alike + other]
same('ring-one-site', 'the octet states that go one way', 8, int(flat(eight)))
same('ring-one-site', 'with those that a complex change of basis makes of them', 8,
     int(flat(eight + turned(np.diag([1, 1j, -1j]), eight))))
# a letter that goes one way round a corner of a singlet ring is an octet ring of the same way (lem:s-one-way-all (i))
corner = lambda m, q: sum(W3**(-q*k)*np.einsum(form, m, eps) for k, form in enumerate(('xr,arp->axp', 'xp,arp->arx', 'xa,arp->xrp')))
closed = lambda c: np.einsum('arp,bpq,cqr->abc', c, eps, eps)
seen_ring = [closed(corner(m, way)) for m in alike]
same('one-rule-phases', 'an operator that goes one way round a corner of a singlet ring makes a ring of the same way', True,
     all(np.allclose(one_way(t, way), t) and np.linalg.norm(t) > 1e-9 for t in seen_ring))
place = 'one-rule-phases'

s = Solution()
seen = {}
for sense in (1, -1):
    mixing.PHASE_SENSE = neutrinos.PHASE_SENSE = sense
    J = mixing.triangle(mixing.quark_ratios()[2])[3]
    seen[sense] = (np.sign(J), neutrinos.neutrino_mixing(s.nu['scale'], s.nu['kappa'])['delta'])
mixing.PHASE_SENSE = neutrinos.PHASE_SENSE = 1
same(place, 'the sign of J for one way and for the other', (1, -1), (int(seen[1][0]), int(seen[-1][0])))
row(place, 'delta where J is positive', '264', seen[1][1])
row(place, 'delta where J is negative', '96', seen[-1][1])
close()
