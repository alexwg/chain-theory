"""Sec. S15 Couplings: the 172 records of alpha(0) as operators, with the ways of each by one rule, and the experiment
in which the order of two observables shows. S27: a history is one linear map although the geometry takes a mean.
"""
import itertools
from math import sqrt

import numpy as np

from ledger import close, row, same


rng = np.random.default_rng(3)
# the ends Q1, q1, Q2, q2 of the two measurements, with 8 observables at a qutrit and 3 at a qubit
KIND = {'Q1': 8, 'q1': 3, 'Q2': 8, 'q2': 3}
ENDS, MIRROR = list(KIND), {'Q1': 'Q2', 'Q2': 'Q1', 'q1': 'q2', 'q2': 'q1'}
products = [(e, i, f, j) for e, f in itertools.combinations(ENDS, 2) for i in range(KIND[e]) for j in range(KIND[f])]
orders = [(q, k) for q in ('q1', 'q2') for k in range(3)]  # a product of two observables at one of the two qubits
where = {x: n for n, x in enumerate(products + orders)}
size = len(where)


def interchanged(x):
    if len(x) == 2:
        return MIRROR[x[0]], x[1]
    a, b = sorted([(MIRROR[x[0]], x[1]), (MIRROR[x[2]], x[3])], key=lambda s: ENDS.index(s[0]))
    return a + b


swap = np.zeros((size, size))
for x, n in where.items():
    swap[where[interchanged(x)], n] = 1
one = np.eye(size)
alike = np.diag([float(len(x) == 4 and x[0][0] == x[2][0]) for x in where])
mixed = np.diag([float(len(x) == 4 and x[0][0] != x[2][0]) for x in where])
order = np.diag([float(len(x) == 2) for x in where])
P = alike + mixed + order@(one - swap)/2@order  # the products, and the differences of the orders
back = (one + (alike + mixed - order)@swap)/2  # returned by the interchange, a difference up to its own sign
A, B = P@(alike + order)@back@P, P@(mixed + order)@back@P
rank = lambda m: round(np.trace(m))
same('record-ways', 'records', 172, rank(P))
same('record-ways', 'returned at the qutrits, at the qubits, at both', (45, 51, 3), (rank(A), rank(B), rank(A@B)))


def ways(d, returned):
    """the dimension of the states that fit: the pair as it was, and each of its d directions if the record returns"""
    fit = [np.ones(d)/sqrt(d)] + (list(np.eye(d)) if returned else [])
    return np.linalg.matrix_rank(np.array(fit))


weight = np.zeros((size, size))
for x, y in itertools.product((0, 1), repeat=2):
    ev, v = np.linalg.eigh(P@(A if x else one - A)@(B if y else one - B)@P)
    v = v[:, ev > 0.5]
    if v.shape[1]:
        turn = np.linalg.qr(rng.normal(size=(v.shape[1],)*2))[0]  # any basis within the eigenspace
        weight += sqrt(ways(3, x)*ways(2, y))*(v@turn)@(v@turn).T
row('record-ways', '1/alpha(0) from these operators', '137.0359991896', 31104/np.trace(weight))
closed = weight@weight - (P + 2*A)@(P + B)
row('record-ways', 'the weights are the root of (P + 2A)(P + B)', '0', np.abs(closed).max(), within=1e-9)

# where the order shows: AB at the one qubit or BA at the other, each qubit beside itself as it was
I, X, Z = np.eye(2), np.array([[0, 1], [1, 0]]), np.diag([1, -1])
ket = lambda a, b: np.kron((a/sqrt(2)).reshape(-1), (b/sqrt(2)).reshape(-1))
unit = lambda v: v/np.linalg.norm(v)
found = unit(ket(X@Z, I) + ket(I, Z@X))
row('order-shows', 'the difference is found', '1', (found@unit(ket(X@Z, I) - ket(I, X@Z)))**2)
row('order-shows', 'the sum is found', '0', (found@unit(ket(X@Z, I) + ket(I, X@Z)))**2, within=1e-9)

# one linear map: a body at one of two places, whose mean sets the energy of each place
a, b, t = 1.0, 0.4, 2.0
state = lambda p: np.array([sqrt(p), sqrt(1 - p)])
energy = lambda p: np.array([a*p + b*(1 - p), b*p + a*(1 - p)])
apart = [np.exp(-1j*energy(p)*t)*state(p) for p in (0.75, 0.25)]  # a record tells the preparation
row('one-map', 'told apart, the overlap less (root 3/2) cos[(a - b)t/2]', '0',
    abs(np.vdot(*apart)) - sqrt(3)/2*np.cos((a - b)*t/2), within=1e-9)
common = np.diag(np.exp(-1j*energy(0.5)*t))  # nothing tells it, and one mean serves both
row('one-map', 'not told apart, the overlap', '0.8660', abs(np.vdot(common@state(0.75), common@state(0.25))))
close()
