"""counts: the integers that the networks of pairs give, and the values that need nothing else: alpha(0), m_p/m_e, and
the vev as counted (the paper's Secs. States, Couplings, Mass, and Hadrons)."""
import itertools
from math import sqrt

import numpy as np

from .inputs import QUBIT, QUQUART, QUTRIT, SURE_MEASUREMENT
from .register import out

# --- the chain functional on small networks: sums over closed lines -------------------------------------------
def perm_sign(p):
    """the sign of a permutation."""
    return int(round(np.linalg.det(np.eye(len(p))[list(p)]))) if p else 1


def closed_lines(p):
    """the number of closed lines of a permutation."""
    seen, n = set(), 0
    for i in range(len(p)):
        if i in seen:
            continue
        n += 1
        while i not in seen:
            seen.add(i)
            i = p[i]
    return n


def color_ways(k):
    """the ways in which k measurements enter one qutrit: a closed line counts 3, and an exchange has a sign: 1, 3,
    6."""
    return sum(perm_sign(p)*QUTRIT**closed_lines(p) for p in itertools.permutations(range(k)))


def plane_chance(rank, d):
    """the chance that two measurements, one at each end of a pair of rank d, both find it, where each finds an
    unrecorded plane of this rank: (rank/d)^2 (thm:known)."""
    return (rank/d)**2


# --- the networks of the charged fermions ---------------------------------------------------------------------
def network(kind, generation):
    """the network of a lepton or a quark of one generation, as links (end, end, dimension, dimension)."""
    links = [('A', 'B', 3, 3), ('B', 'D', 3, 3), ('D', 'A', 3, 3)]  # the core ring of three qutrits
    corner = 'D'
    if kind == 'quark':
        links += [('D', 'C', 3, 3), ('C', 'string', 3, 3)]  # the color qutrit and its string
        corner = 'C'
    links += [(corner, 'H', 3, 4)]  # the hub that holds the dark doublet
    links += [('H', 'h%d' % k, 4, 2) for k in range(3)] + [('h0', 'h1', 2, 2)]
    for c, behind_hub in (('A', generation > 1), ('B', generation > 2)):  # the two docks
        if behind_hub:
            links += [(c, 'K' + c, 3, 4)] + [('K' + c, 'k%s%d' % (c, k), 4, 2) for k in range(3)]
            links += [('k%s0' % c, 'k%s1' % c, 2, 2), ('k%s2' % c, 'dock' + c, 2, 2)]
        else:
            links += [(c, 'dock' + c, 3, 2)]
    return links


def labels_reached(links, dock):
    """the hubs whose in-leg a measurement at this dock reaches. What it finds passes every qutrit and qubit and stops
    at a hub, since a ququart passes no pair (3 + 2 < 4 + 2) (lem:s-read)."""
    out, seen, todo = set(), set(), [dock]
    while todo:
        x = todo.pop()
        seen.add(x)
        for a, b, _, _ in links:
            for p, q in ((a, b), (b, a)):
                if p != x or q in seen:
                    continue
                if q[0] not in 'HK':
                    todo.append(q)
                elif x in ('A', 'B', 'C', 'D'):
                    out.add(q)
    return out


def first_power(links):
    """the first power S1 = (mu - sigma) 3^u (eq:S1): the ways that a body leaves open at one measurement. The two
    measurements fix a label together, where both reach the in-leg of its hub."""
    mu = sum(da*db for _, _, da, db in links)  # the states of all links
    sigma = sum(da*db for a, b, da, db in links if 'dock' in a or 'dock' in b)  # those of the two dock links
    hubs = {x for link in links for x in link[:2] if x[0] in 'HK'}
    recorded = labels_reached(links, 'dockA') & labels_reached(links, 'dockB')
    return (mu - sigma)*QUTRIT**len(hubs - recorded)


# --- the records of two measurements on the qutrit-qubit link --------------------------------------------------
def records():
    """(number, ways) for each class of records (tab:alphahand). The exchange of the two measurements permutes the
    records. A record that it returns, even or odd, comes back in as many ways as the open qudits have states of the
    same parity, and any other record counts once."""
    n3, n2 = QUTRIT**2 - 1, QUBIT**2 - 1  # traceless letters at each end

    def classes(items, exchange, open_even, open_odd):
        returned = sum(1 for r in items if exchange(r) == r)  # the trace of the exchange
        even, odd = (len(items) + returned)//2, (len(items) - returned)//2
        return [(even, max(open_even, 1)), (odd, max(open_odd, 1))]

    def traded(r):
        return r[1], r[0]

    pair_even, pair_odd = QUBIT*(QUBIT + 1)//2, QUBIT*(QUBIT - 1)//2  # two open qubits: 3 even, 1 odd
    out = classes(list(itertools.product(range(n3), repeat=2)), traded, pair_even, pair_odd)
    mixed = list(itertools.product((0, 1), (0, 1), range(n3), range(n2)))  # one letter at each kind of end
    out += classes(mixed, lambda r: (1 - r[0], 1 - r[1], r[2], r[3]), QUBIT, 0)
    out += classes(list(itertools.product(range(n2), repeat=2)), traded, QUTRIT, 0)
    out += classes([('commutator', s) for s in range(n2)], lambda r: r, QUTRIT*QUBIT, 0)
    return [(n, k) for n, k in out if n]


def reversal_share():
    """how many of the junction's records stay as the unit of charge leaves: (172 - 14)/2 of 172 (tab:factors)."""

    def trace_of_transpose(d):  # on the traceless letters of a qudit
        eps = np.array([[0, 1], [-1, 0]]) if d == 2 else np.eye(d)
        total = 0.0
        for i in range(d):
            for j in range(d):
                unit = np.zeros((d, d))
                unit[i, j] = 1
                total += np.sum(unit*(eps@unit.T@np.linalg.inv(eps)))
        return int(round(total)) - 1  # less the unit letter

    def pairs(*x):
        return sum(a*b for a, b in itertools.combinations(x, 2))

    n3, n2 = QUTRIT**2 - 1, QUBIT**2 - 1
    r3, r2 = trace_of_transpose(3), trace_of_transpose(2)
    total, trace = pairs(n3, n3, n2, n2) + n2, pairs(r3, r3, r2, r2) + r2
    return (total + trace)//2, total

LEPTON = [first_power(network('lepton', g)) for g in (1, 2, 3)]  # 67, 963, 3969
QUARK = [first_power(network('quark', g)) for g in (1, 2, 3)]  # 85, 1125, 4455
RECORDS = records()
N_RECORDS = sum(n for n, _ in RECORDS)  # 172
SUM_WAYS = sum(n*k for n, k in RECORDS)  # 319
SUM_ROOTS = sum(n*sqrt(k) for n, k in RECORDS)  # 79 + 48 sqrt2 + 42 sqrt3 + 3 sqrt6
WHOLE_ARM = (QUTRIT*QUBIT)**2  # 36, the directions of a measured link
UNMEASURED_ARM = (QUTRIT**2 - 1)*(QUBIT**2 - 1)  # 24, those of the unmeasured link, traceless at both ends
REGISTER = UNMEASURED_ARM*WHOLE_ARM**2  # 31104, the N of eq:alpha
NUCLEON = QUTRIT**2*SUM_WAYS  # 2871, with the 9 outcomes on the unmeasured string
INSERTION = WHOLE_ARM**3 - QUQUART**2  # 36^3 - 4^2, the S of eq:massform for charged matter
KEPT, KEPT_OF = reversal_share()  # 79 of 172
PLACES = QUQUART*(QUQUART - 1)  # 12, the placements of a relic: the ordered choices of two of its four spokes


def check_integers():
    """compares each integer with a second formula."""
    u = (0, 2, 3)
    assert LEPTON == [3**u[g - 1]*(27 + 40*g) for g in (1, 2, 3)] == [67, 963, 3969]
    assert QUARK == [3**u[g - 1]*(45 + 40*g) for g in (1, 2, 3)] == [85, 1125, 4455]
    assert N_RECORDS == 8*8 + 4*8*3 + 3*3 + 3 == KEPT_OF == 172 and KEPT == 79
    weights = {}
    for n, k in RECORDS:
        weights[k] = weights.get(k, 0) + n
    assert weights == {1: 79, 2: 48, 3: 42, 6: 3} and SUM_WAYS == 319 and NUCLEON == 2871
    assert REGISTER == 31104 and INSERTION == 46640
    assert [color_ways(k) for k in (0, 1, 2)] == [1, 3, 6]


# --- the values that need the counts alone --------------------------------------------------------------------
ALPHA = out('alpha', SURE_MEASUREMENT*SUM_ROOTS/REGISTER)  # alpha(0), eq:alpha
# m_p/m_e, eq:proton
PROTON = out('m_p', (NUCLEON/LEPTON[0])**2*(1 - ALPHA**3)*(1 - ALPHA**3 - ALPHA**2*(1 - ALPHA)/3))
HYDROGEN = 1 + 1/PROTON  # a hydrogen atom over its proton
V_COUNT = (INSERTION/LEPTON[0])**2  # the vev as counted, at m_H (Sec. Mass)
OTHER_PAIRS = WHOLE_ARM - 1  # 35, the other states of the electron's two dock links (Sec. Gravity)
