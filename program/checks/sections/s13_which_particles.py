"""Sec. S13, Which particles exist: the finite part of the proof, counted again from the definitions.

1  every body on a ring of three qutrits whose loops are the ring's and one through each hub, up to intermediate qubits:
   the enumeration of Which bodies exist
2  the sterile networks with the same loops, and one more, at every size
3  a full qutrit with one link of rank three and two links to qubits: what a found pair leaves of the third link
4  every network of up to seven sites that is open at two docks alone
5  bodies with a dark doublet and a ring of links of rank three that names the weak dock: all, at every size, with one hub
   and two, without a string and with one; the lightest that fail; and the kind that comes in with hubs on the ring
6  swaps on the bodies: the dark links stay, whatever path a swap may take, and which inner links light can take
"""
import itertools
import random
from collections import Counter

import numpy as np
from ledger import close, row, same

HERE = 'which-particles'
ENUM = 'contact-census'
RING = ('A', 'B', 'C')                        # the corners of the ring; Q is the qutrit of the string


# ---- 1 and 2: bodies as tables of how their arms are joined -------------------------------------------------------
def joins(caps, docks, bares):
    """all ways to end the arms: legs[i] has caps[i] arms, 3 for a hub's (2,4) links and 1 for a bare leg of a qutrit.
    An arm ends free, as a dock or (at a hub) as a dark doublet, or on another arm. Two arms of one hub join by a
    tick. Two of two hubs join by a tick or share a qubit. Any other two arms meet in one way."""
    n = len(caps)
    pairs = list(itertools.combinations(range(n), 2))

    def free(i, d, b, rest):
        if i == n:
            if d == b == 0 and sum(rest) % 2 == 0:
                yield rest
            return
        for x in range(min(caps[i], d) + 1):
            for y in range(min(caps[i] - x, b) + 1 if caps[i] == 3 else 1):
                yield from free(i + 1, d - x, b - y, rest + ((caps[i] - x - y),))

    def fill(k, r, done):
        if k == len(pairs):
            if not any(r):
                yield done
            return
        i, j = pairs[k]
        for x in range(min(r[i], r[j]) + 1):
            left = list(r)
            left[i] -= x
            left[j] -= x
            if j == n - 1 and left[i]:
                continue
            for shared in range(x + 1) if caps[i] == caps[j] == 3 else (0,):
                yield from fill(k + 1, left, done + ((x, shared),))

    def frees(i, d, b, acc):
        if i == n:
            if d == b == 0:
                yield acc
            return
        for x in range(min(caps[i], d) + 1):
            for y in range(min(caps[i] - x, b) + 1 if caps[i] == 3 else 1):
                yield from frees(i + 1, d - x, b - y, acc + ((x, y),))

    for ends in frees(0, docks, bares, ()):
        rest = [c - x - y for c, (x, y) in zip(caps, ends)]
        if sum(rest) % 2:
            continue
        for ticks in itertools.product(*[(0, 1) if c == 3 and r >= 2 else (0,) for c, r in zip(caps, rest)]):
            for table in fill(0, [r - 2*t for r, t in zip(rest, ticks)], ()):
                yield ends, ticks, table


def bodies(string, docks=2, bares=1):
    """the bodies up to isomorphism: (where the legs start, which hold hubs, direct links of Q, ends, ticks, table)"""
    slots = list(RING) + ['Q', 'Q']*string
    for direct in (((), ('A',), ('A', 'B')) if string else ((),)):
        legs = [x for x in slots if x not in direct and x != 'Q'] + ['Q']*(2*string - len(direct))
        n = len(legs)
        pairs = list(itertools.combinations(range(n), 2))
        corners, color = [i for i in range(n) if legs[i] != 'Q'], [i for i in range(n) if legs[i] == 'Q']
        turns = [dict(zip(corners + color, p + q)) for p in itertools.permutations(corners)
                 for q in itertools.permutations(color)]
        where = {p: k for k, p in enumerate(pairs)}
        for hubs in itertools.product((3, 1), repeat=n):
            if hubs != max(tuple(hubs[t[i]] for i in range(n)) for t in turns):
                continue
            keep = [t for t in turns if all(hubs[t[i]] == hubs[i] for i in range(n))]
            for ends, ticks, table in joins(hubs, docks, bares):
                me = ends, ticks, table
                if all((tuple(ends[t[i]] for i in range(n)), tuple(ticks[t[i]] for i in range(n)),
                        tuple(table[where[tuple(sorted((t[i], t[j])))]] for i, j in pairs)) <= me for t in keep):
                    yield legs, hubs, direct, ends, ticks, table, pairs


def groups(items, links):
    up = {x: x for x in items}

    def top(x):
        while up[x] != x:
            x = up[x]
        return x
    for a, b in links:
        up[top(a)] = top(b)
    return {x: top(x) for x in items}


def one_piece(legs, hubs, direct, table, pairs):
    """whether the dark links form one piece: the ring, Q, and the hubs"""
    nodes = ['ring'] + ['Q']*('Q' in legs or bool(direct)) + [i for i, h in enumerate(hubs) if h == 3]
    links = [('ring', 'Q')]*bool(direct) + [(i, 'Q' if legs[i] == 'Q' else 'ring') for i, h in enumerate(hubs) if h == 3]
    links += [p for p, (x, shared) in zip(pairs, table) if shared]
    return len(set(groups(nodes, links).values())) == 1


def parts(legs, direct, ends, table, pairs):
    """the parts off the ring: (corners that each hangs from, its docks, its dark doublets)"""
    nodes = list(range(len(legs))) + ['Q']
    top = groups(nodes, [(i, 'Q') for i, x in enumerate(legs) if x == 'Q'] + [p for p, t in zip(pairs, table) if t[0]])
    out = {}
    for i, x in enumerate(legs):
        c, d, b = out.setdefault(top[i], [set(), 0, 0])
        c |= {x} - {'Q'}
        out[top[i]][1:] = [d + ends[i][0], b + ends[i][1]]
    if direct:
        out.setdefault(top['Q'], [set(), 0, 0])[0] |= set(direct)
    return [tuple(v) for v in out.values()]


def weak_docks(split):
    """what the ring names as the weak dock, taken either way round, from every corner of the dark doublet's part"""
    named = []
    for way in (1, -1):
        for k, corner in enumerate(RING):
            if any(corner in c and b for c, d, b in split):
                goes_to = RING[(k + way) % 3]
                named.append([(len(c), d) for c, d, b in split if goes_to in c][0] + (goes_to,))
    return named


def defined(split):
    """the charge is defined if each corner that is named holds one dock of its own"""
    named = weak_docks(split)
    return len(named) == 2 and all(c == 1 and d == 1 for c, d, _ in named)


count = Counter()
survive = []
for string in (0, 1):
    for legs, hubs, direct, ends, ticks, table, pairs in bodies(string):
        if not one_piece(legs, hubs, direct, table, pairs):
            continue
        split = parts(legs, direct, ends, table, pairs)
        count[string] += 1
        count['parity', all((d + b - len(c)) % 2 == 0 for c, d, b in split)] += 1
        single = all(len(c) == 1 for c, _, _ in split)
        count['hang from one corner', string] += single
        count['agree', defined(split) == single] += 1
        if single:
            dark = [i for i, e in enumerate(ends) if e[1]][0]
            up = not string or legs[dark] == 'Q' and direct and [c for c, d, b in split if b][0] == set(direct)
            if up:
                survive.append((string, sum(h == 3 for h in hubs)))
same(ENUM, 'bodies on the ring, without a string and with one', (59, 18592), (count[0], count[1]))
same(ENUM, 'in all', 18651, count[0] + count[1])
same(ENUM, 'a part has as many open ends as corners, modulo two: exceptions', 0, count['parity', False])
same(ENUM, 'the ring names one weak dock just where each part hangs from one corner: exceptions', 0, count['agree', False])
same(ENUM, 'those bodies, without a string and with one', (3, 225),
     (count['hang from one corner', 0], count['hang from one corner', 1]))
same(ENUM, 'with an up-type quark where there is a string: (string, hubs)',
     [(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3)], sorted(survive))
same('sterile-webs', 'sterile networks by hubs, none to three', (1, 3, 12, 24),
     tuple(Counter(sum(h == 3 for h in b[1]) for b in bodies(0, 1, 0))[g] for g in range(4)))


# ---- 3: one link of rank three -------------------------------------------------------------------------------------
def site_weights(theta):
    """the weights of the ends at a qutrit in the state epsilon_3: of a link to a qubit, and of the third link"""
    planes = np.eye(3)[:, [0, 1]], np.array([[1, 0], [0, np.cos(theta)], [0, np.sin(theta)]])
    eps = np.array([[[(i - j)*(j - k)*(k - i)/2 for k in range(3)] for j in range(3)] for i in range(3)])
    state = np.einsum('ijk,ia,jb->abk', eps, *planes)
    first, third = np.einsum('abk,cbk->ac', state, state), np.einsum('abk,abl->kl', state, state)
    return [sorted(np.linalg.eigvalsh(m/np.trace(m))) for m in (first, third)]


worst = 0
for theta in np.linspace(0, np.pi/2, 91):
    s, c = np.sin(theta)**2, np.cos(theta)
    want = sorted([1/(2 + s), (1 + s)/(2 + s)]), sorted([s/(2 + s), (1 - c)/(2 + s), (1 + c)/(2 + s)])
    worst = max([worst] + [abs(x - y) for w, g in zip(want, site_weights(theta)) for x, y in zip(w, g)])
same(HERE, 'the ends have the weights 1 : 1 + sin^2 and sin^2 : 1 - cos : 1 + cos', True, worst < 1e-12)
same(HERE, 'full at the qubits: the weights of the third link', (0, 0, 1),
     tuple(int(round(x)) for x in site_weights(0)[1]))
EPS3 = np.array([[[(i - j)*(j - k)*(k - i)/2 for k in range(3)] for j in range(3)] for i in range(3)])
corner = EPS3[:, :, :2]                                          # a corner with a dock: two links of rank three, one of two
weights = np.linalg.eigvalsh(np.einsum('ijk,ljk->il', corner, corner)/(corner**2).sum())
same(HERE, 'a corner with a dock: the weights of each (3,3) link, in quarters', (1, 1, 2),
     tuple(int(round(4*x)) for x in weights))


# ---- 4: networks that are open at two docks alone -----------------------------------------------------------------
def two_docks(inner):
    """all connected networks with these sites and two docks, one link at most between two sites"""
    dims = list(inner) + [2, 2]
    need = list(inner) + [1, 1]
    n = len(dims)

    def grow(v, left, links):
        while v < n and left[v] == 0:
            v += 1
        if v == n:
            if len(set(groups(range(n), links).values())) == 1:
                yield links
            return
        after = [u for u in range(v + 1, n) if left[u]]
        for others in itertools.combinations(after, left[v]):
            rest = list(left)
            rest[v] = 0
            for u in others:
                rest[u] -= 1
            yield from grow(v + 1, rest, links + tuple((v, u) for u in others))
    yield from grow(0, need, ())


def kept_name(inner, links):
    """None if a dock is on a dark link or an intermediate qubit is left, else one name for all orders of the sites"""
    dims = list(inner) + [2, 2]
    near = {v: {a + b - v for a, b in links if v in (a, b)} for v in range(len(dims))}
    if any(dims[a]*dims[b] > 6 for a, b in links if max(a, b) >= len(inner)):
        return None
    for v in range(len(inner)):
        if dims[v] == 2:
            a, b = near[v]
            if min(dims[a], dims[b]) == 2 and max(dims[a], dims[b]) <= 3 and b not in near[a]:
                return None
    name = {v: (dims[v], len(near[v])) for v in near}
    for _ in dims:
        name = {v: hash((name[v], tuple(sorted(name[u] for u in near[v])))) for v in near}
    return tuple(sorted(name.values()))


def look(inner, links):
    """(ways, loops, whether some qutrit has one link of rank three, a dock, and one more link to a qubit, a dark link)"""
    dims = list(inner) + [2, 2]
    empty = False
    for v, d in enumerate(inner):
        near = [a + b - v for a, b in links if v in (a, b)]
        others = sorted(dims[u] for u in near)
        empty |= d == 3 and others[:2] == [2, 2] and others[2] > 2 and max(near) >= len(inner)
    return (sum(dims[a]*dims[b] for a, b in links if max(a, b) < len(inner)), len(links) - len(dims) + 1, empty,
            any(dims[a]*dims[b] > 6 for a, b in links))


found = {}
for size in range(1, 8):
    for inner in itertools.combinations_with_replacement(range(5, 1, -1), size):
        if sum(inner) % 2 or max(inner) == 2 or 3*len(inner) + sum(inner) > 34 - 4*(max(inner) == 5):
            continue
        for links in two_docks(inner):
            name = kept_name(inner, links)
            if name:
                found[name] = look(inner, links) + (inner,)
bodies_two = [x for x in found.values() if x[3] and not x[2]]
same(HERE, 'two docks alone: ways of those with one loop, with an empty dark link and without', ([21, 25], [36]),
     (sorted(x[0] for x in found.values() if x[1] == 1 and x[2]), sorted(x[0] for x in bodies_two if x[1] == 1)))
same(HERE, 'the least ways of a body, the next, and the number of bodies with the least', (36, 45, 1),
     tuple(sorted({x[0] for x in bodies_two})[:2]) + (sum(x[0] == 36 for x in bodies_two),))
same(HERE, 'a network of qubits and qutrits has two qutrits, and falls apart, or 45 ways or more: exceptions', 0,
     sum(max(x[4]) == 3 and not (x[2] if x[4].count(3) == 2 else x[0] >= 45) for x in found.values() if x[3]))
same(HERE, 'loops as half the sum of the levels less two: exceptions', 0,
     sum(2*x[1] != sum(d - 2 for d in x[4]) for x in found.values()))


# ---- 5: a dark doublet --------------------------------------------------------------------------------------------
"""A network is drawn on its hubs (H) and qutrits (T), joined by rows of k qubits. The dark doublet is on the first hub, a
dock on a hub stands behind one qubit, and the string starts at a qutrit. Up to intermediate qubits, there are finitely
many with h hubs, so all means at every size."""
ROWS = {'TT': {0: 9, 1: 12}, 'HT': {0: 12, 1: 14}, 'HH': {0: 16, 1: 16, 2: 20}}          # the ways of a row by its qubits


def one_dark_piece(kind, links, string):
    """each ququart a hub, with one link to a qutrit and none to a ququart, and all hubs and qutrits in one dark piece"""
    for v, x in enumerate(kind):
        near = [kind[a + b - v] for a, b, k in links if k == 0 and a != b and v in (a, b)]
        if x == 'H' and (near.count('T'), near.count('H')) != (1, 0):
            return False
    held = [(a, b) for a, b, k in links if k == 0 or k == 1 and kind[a] == kind[b] == 'H']
    return len(set(groups(range(len(kind)), held).values())) == 1


def networks(hubs, string):
    """all networks with two docks, a dark doublet, at most one string, and one loop more than hubs: (sites, docks, links,
    ways)"""
    kind = 'H'*hubs + 'T'*(3 + string)
    n = len(kind)
    start = hubs if string else None
    pairs = [(a, b) for a in range(n) for b in range(a, n)]
    turns = [p + q for p in itertools.permutations(range(hubs)) for q in itertools.permutations(range(hubs, n))]
    seen = {}

    def grow(k, left, ways, links):
        done = pairs[k][0] if k < len(pairs) else n                    # the sites that have all their rows
        if done and (left[done - 1] or kind[done - 1] == 'H' and not any(x == done - 1 and not p for x, _, p in links)):
            return
        if k == len(pairs):
            yield links, ways
            return
        a, b = pairs[k]
        if a == b:
            for m in range(left[a]//2 + 1):
                rest = left[:a] + [left[a] - 2*m] + left[a + 1:]
                yield from grow(k + 1, rest, ways + m*{'T': 16, 'H': 20}[kind[a]], links + [(a, a, 2)]*m)
            return
        rows = ROWS[''.join(sorted(kind[a] + kind[b]))]
        if kind[a] == 'H':                                             # a hub has one link to a qutrit and none to a hub
            rows = {q: w for q, w in rows.items() if q or kind[b] == 'T' and not any(x == a and not p for x, _, p in links)}
        for m in range(min(left[a], left[b]) + 1):
            for on in itertools.combinations_with_replacement(rows, m):
                more = links + [(a, b, q) for q in on]
                if on.count(0) < 2:
                    rest = list(left)
                    rest[a] -= m
                    rest[b] -= m
                    yield from grow(k + 1, rest, ways + sum(rows[q] for q in on), more)

    for docks in itertools.combinations_with_replacement(range(n), 2):
        left = [4]*hubs + [3]*(3 + string)
        for v in (0, start) + docks:
            if v is not None:
                left[v] -= 1
        if min(left) < 0:
            continue
        for links, ways in grow(0, left, 8 + 9*string + 8*sum(kind[v] == 'H' for v in docks), []):
            if one_dark_piece(kind, links, start):
                name = min((p[0], start is not None and p[start], tuple(sorted(p[v] for v in docks)), tuple(sorted(
                    (*sorted((p[a], p[b])), k) for a, b, k in links))) for p in turns)
                seen[name] = kind, docks, links, ways
    return list(seen.values())


class Drawn:
    """a network, qudit by qudit"""
    def __init__(self, kind, docks, links, ways, string=None):
        self.ways, self.hubs, self.d, self.links = ways, kind.count('H'), [4 if x == 'H' else 3 for x in kind], []
        self.dark = self.new(0, 2)
        if string is not None:
            self.new(string, 3)
        self.docks = [self.new(self.new(v, 2) if self.d[v] == 4 else v, 2) for v in docks]
        for a, b, k in links:
            for _ in range(k):
                a = self.new(a, 2)
            self.links.append((a, b))
        self.near = {v: [] for v in range(len(self.d))}
        for k, (a, b) in enumerate(self.links):
            self.near[a].append((b, k))
            self.near[b].append((a, k))

    def new(self, at, d):
        self.d.append(d)
        self.links.append((at, len(self.d) - 1))
        return len(self.d) - 1

    def loops(self):
        """all closed loops, as rows of qudits"""
        def go(row):
            for u, _ in self.near[row[-1]]:
                if u == row[0] and len(row) > 2 and row[1] < row[-1]:
                    yield row
                elif u > row[0] and u not in row:
                    yield from go(row + (u,))
        return [x for v in range(len(self.d)) for x in go((v,))]

    def off(self, ring):
        """the parts that are left once the links of the ring are cut"""
        cut = {frozenset(x) for x in zip(ring, ring[1:] + ring[:1])}
        return groups(range(len(self.d)), [x for x in self.links if frozenset(x) not in cut])

    def names(self, ring):
        """whether the docks and the dark doublet hang from the ring at three different qudits, each from one alone"""
        top = self.off(ring)
        at = [{v for v in ring if top[v] == top[x]} for x in self.docks + [self.dark]]
        return all(len(x) == 1 for x in at) and len(set.union(*at)) == 3

    def rings(self):
        """the loops whose links all have rank three or more"""
        return [x for x in self.loops() if all(min(self.d[a], self.d[b]) >= 3 for a, b in zip(x, x[1:] + x[:1]))]

    def quarks(self, ring, site):
        """whether the string's qutrit is on the ring, or joined to it by a link of rank three, with the dark doublet"""
        top = self.off(ring)
        if site in ring:                                               # there, it stands next to the dark doublet's corner
            turn = [top[v] for v in ring if top[v] in {top[x] for x in self.docks + [self.dark, site]}]
            here = turn.index(top[site])
            return top[self.dark] in (turn[here - 1], turn[(here + 1) % len(turn)])
        return any(u in ring and self.d[u] == 3 for u, _ in self.near[site]) and top[site] == top[self.dark]

    def reach(self, dock):
        """the links to which the pair of a measurement comes"""
        def rank(k):
            return min(self.d[v] for v in self.links[k])
        hit, todo = set(), [(dock, None, (dock,))]
        while todo:
            v, by, on = todo.pop()
            for u, k in self.near[v]:
                if u not in on and (by is None or rank(by) + rank(k) >= self.d[v] + 2):
                    hit.add(k)
                    todo.append((u, k, on + (u,)))
        return hit

    def measured(self, ring):
        """how many docks a ququart stops before the ring, and the ways at one measurement with the open hub labels"""
        cut = {frozenset(x) for x in zip(ring, ring[1:] + ring[:1])}
        hit = [self.reach(w) for w in self.docks]
        stopped = sum(not any(frozenset(self.links[k]) in cut for k in x) for x in hit)
        labels = [k for v in range(self.hubs) for u, k in self.near[v] if self.d[u] == 3]
        return stopped, self.ways*3**sum(not all(k in x for x in hit) for k in labels)


def sort(hubs, string):
    """the networks by their ways: those of the lemma, the least with a ring of rank three that does not name the weak dock,
    the least without such a ring, and those in which one quark alone can be: a hub lies between the ring and the string, or
    the string hangs with a dock"""
    left, unnamed, bare, alone = Counter(), [], [], Counter()
    for kind, docks, links, ways in networks(hubs, string):
        net = Drawn(kind, docks, links, ways, hubs if string else None)
        rings = net.rings()
        named = [x for x in rings if net.names(x)]
        if named:
            both = not string or any(net.quarks(x, hubs) for x in named)          # the string's qutrit is number hubs
            (left if both else alone)[ways] += 1
        else:
            (unnamed if rings else bare).append(ways)
    return dict(left), min(unnamed), min(bare), dict(alone)


one, two, quark, quark2 = sort(1, 0), sort(2, 0), sort(1, 1), sort(2, 1)
same(HERE, 'one hub, all networks: those of the lemma, the least that names no dock, the least without a ring',
     ({67: 1}, 69, 66), one[:3])
same(HERE, 'two hubs, all networks', ({107: 1}, 99, 96), two[:3])
same(HERE, 'one hub and a string, all networks: those of the lemma, and those with one quark alone', ({85: 2}, {85: 2}),
     quark[::3])
same(HERE, 'two hubs and a string, all networks', ({125: 3}, {125: 3, 118: 4, 114: 2}), quark2[::3])
same(HERE, 'ways at one measurement: leptons and quarks', ((67, 963, 3969), (85, 1125, 4455)),
     tuple(tuple(3**u*(ring + 40*h) for h, u in ((1, 0), (2, 2), (3, 3))) for ring in (27, 45)))
for name, ways, found in (('that the lemma leaves', 67, *one[0]), ('that the lemma leaves', 107, *two[0]),
                          ('that the lemma leaves', 85, *quark[0]), ('that the lemma leaves', 125, *quark2[0]),
                          ('without a ring of rank three', 66, one[2]), ('without a ring of rank three', 96, two[2]),
                          ('whose ring names no one weak dock', 69, one[1]), ('whose ring names no one weak dock', 99, two[1])):
    row(HERE, 'the network of %d ways, %s' % (ways, name), str(ways), found)


def any_ring():
    """two hubs, any loop as the ring: the least S_1 where both pairs come to it and neither to the hub of the dark doublet"""
    for kind, docks, links, ways in networks(2, 0):
        net = Drawn(kind, docks, links, ways)
        label = next(k for u, k in net.near[0] if net.d[u] == 3)
        if not any(label in net.reach(w) for w in net.docks):
            yield from ((x[1], ways) for x in map(net.measured, filter(net.names, net.loops())) if x[0] == 0)


count, held = min(any_ring())
row(HERE, 'a fourth kind, with hubs on the ring: ways', '99', held)
row(HERE, 'a fourth kind, with hubs on the ring: S_1', '297', count)
row(HERE, 'a fourth kind, with hubs on the ring: the mass in MeV at leading order', '10', 0.51099895*(count/67)**2)


def exchanged(net, ring=()):
    """whether a relabeling exchanges the two docks and keeps the rest, and the way round the ring if one is given"""
    n, step = len(net.d), set(zip(ring, ring[1:] + ring[:1]))
    x, y = net.docks
    near = [{u for u, _ in net.near[v]} for v in range(n)]

    def go(turn):
        v = len(turn)
        if v == n:
            return True
        for u in (y,) if v == x else (x,) if v == y else (net.dark,) if v == net.dark else range(n):
            if u not in turn and net.d[u] == net.d[v] and len(near[u]) == len(near[v]) and all(
                    (w in near[v]) == (turn[w] in near[u]) and ((w, v) in step) == ((turn[w], u) in step)
                    and ((v, w) in step) == ((u, turn[w]) in step) for w in range(v)) and go(turn + (u,)):
                return True
        return False
    return go(())


free = [Drawn(*x) for x in networks(1, 0)]
electron, ring = next((net, x) for net in free for x in net.rings() if net.names(x))
same(HERE, 'a relabeling exchanges two bare docks: without the direction of the ring, and with it', (True, False),
     (exchanged(electron), exchanged(electron, ring)))
least = min(net.measured(x)[1] for net in free if not any(map(net.names, net.rings())) for x in net.rings())
row(HERE, 'a lepton whose ring names no weak dock: S_1', '207', least)
row(HERE, 'a lepton whose ring names no weak dock: the mass in MeV at leading order', '4.9', 0.51099895*(least/67)**2)
row('relic-anatomy', 'the network of 21 ways: its mass over the relic\'s', '0.34', (21/36)**2)


# ---- 6: swaps ------------------------------------------------------------------------------------------------------
NETS = {'electron': 'tA-tB tB-tC tC-tA tA-f1 f1-q1 f1-q2 q1-q2 f1-qe tB-x tC-y',
        'muon': 'tA-tB tB-tC tC-tA tA-f1 f1-q1 f1-q2 q1-q2 f1-qe tB-f2 f2-q3 f2-q4 q3-q4 f2-q5 q5-x tC-y',
        'quark': 'tA-tB tB-tC tC-tA tA-tD tD-tX tD-f1 f1-q1 f1-q2 q1-q2 f1-qe tB-x tC-y',
        'relic': 'f1-q1 f1-q2 q1-q2 f1-q3 f1-q4 q3-x q4-y',
        '21': 'tA-tB tA-q1 q1-tB tA-x tB-y', '25': 'tA-tB tA-q1 q1-q2 q2-tA tB-x tB-y',
        'N1': 'tA-tB tB-tC tC-tA tA-f1 f1-q1 f1-q2 q1-q2 f1-q3 q3-tB tC-x',
        'N2': 'tA-tB tB-tC tC-tA tA-f1 f1-q1 f1-q2 q1-q2 f1-q3 tB-f2 f2-q4 f2-q5 q4-q5 f2-q6 q3-q6 tC-x'}


def network(text):
    """dimensions and links, with a tick and a qutrit of the vacuum at each dock"""
    links = [tuple(x.split('-')) for x in text.split()]
    for w in ('x', 'y'):
        if w in {v for x in links for v in x}:
            links += [(w, 'q' + w), ('q' + w, 'tK' + w)]
    return {v: {'t': 3, 'f': 4}.get(v[0], 2) for x in links for v in x}, links


def orientations(dim, links):
    """directed links, each full site as balanced as its links allow"""
    near = Counter(v for x in links for v in x)
    last = {v: k for k, x in enumerate(links) for v in x}

    def turn(k, net, done):
        if k == len(links):
            yield frozenset(done)
            return
        for a, b in (links[k], links[k][::-1]):
            net[a] += 1
            net[b] -= 1
            if all(last[v] > k or near[v] < dim[v] or abs(net[v]) == dim[v] % 2 for v in (a, b)):
                yield from turn(k + 1, net, done + [(a, b)])
            net[a] -= 1
            net[b] += 1
    yield from turn(0, Counter(), [])


def related(dim, near, b, r):
    """the sites to which a path of two links or more leads from b, of rank r at least at every site between"""
    out, seen, todo = set(), set(), [(x, b, min(dim[b], dim[x])) for x in near[b]]
    while todo:
        v, u, rank = todo.pop()
        if (v, u, rank) in seen:
            continue
        seen.add((v, u, rank))
        for w in near[v] - {u}:
            on = rank + min(dim[v], dim[w]) - dim[v]
            if on >= r and w != b:
                out.add(w)
                todo.append((w, v, on))
    return out


def swaps(dim, links, any_path=False):
    """every swap of two links without a ququart: a ket end with a bra end, one rank for the four links, no dark link for
    a measurable pair, no second link between two sites, no link of a core, and nothing split off"""
    near = {v: set() for v in dim}
    kind = {}
    for a, b in links:
        near[a].add(b)
        near[b].add(a)
        kind[a, b], kind[b, a] = 1, -1
    ring = {frozenset(x) for x in links if set(x) <= {'tA', 'tB', 'tC'} and {'tA', 'tB', 'tC'} <= set(dim)
            and all(len(near[v] & {'tA', 'tB', 'tC'}) == 2 for v in x)}
    for a, b in kind:
        if 4 in (dim[a], dim[b]) or frozenset((a, b)) in ring:
            continue
        r = min(dim[a], dim[b])
        for c in dim if any_path else related(dim, near, b, r):
            for d in near[c]:
                if len({a, b, c, d}) < 4 or 4 in (dim[c], dim[d]) or kind[b, a] == kind[c, d] or frozenset((c, d)) in ring:
                    continue
                if not min(dim[c], dim[d]) == min(dim[b], dim[c]) == min(dim[a], dim[d]) == r or c in near[b] or d in near[a]:
                    continue
                if dim[b]*dim[c] == 4 or dim[b]*dim[c] == 6 and max(dim[a]*dim[b], dim[c]*dim[d]) > 6:
                    continue
                new = links - {(a, b), (b, a), (c, d), (d, c)}
                new |= {(b, c) if kind[b, a] == 1 else (c, b), (a, d) if kind[a, b] == 1 else (d, a)}
                if len(set(groups(dim, new).values())) == 1:
                    yield new, {frozenset((a, b)), frozenset((c, d))}


def dark(dim, links):
    return {frozenset(x) for x in links if dim[x[0]]*dim[x[1]] > 6}


rng, tried, changed, taken = random.Random(7), 0, 0, {}
for name, text in NETS.items():
    dim, links = network(text)
    inside = {frozenset(x) for x in links if not {'x', 'y', 'qx', 'qy'} & set(x)}
    every = list(orientations(dim, links))
    for start in rng.sample(every, min(4, len(every))):              # any two ends as b and c, forty swaps in a row
        now, first = start, dark(dim, start)
        for _ in range(40):
            choice = [x for x, _ in swaps(dim, now, True)]
            if not choice:
                break
            tried += len(choice)
            now = rng.choice(choice)
            left = first ^ dark(dim, now)
            changed += any(name != 'quark' or not {'tD', 'tX'} & x for x in left)
    taken[name] = sum(any(used & inside and any(back == start for back, _ in swaps(dim, new)) for new, used in
                          swaps(dim, start)) and name != 'quark' for start in rng.sample(every, min(12, len(every))))
same(HERE, 'swaps with any two ends as b and c, forty in a row, that change a dark link of a body', 0, changed)
same(HERE, 'the test had swaps', True, tried > 1000)
same(HERE, 'networks from which a swap with an undo takes an inner link', ['21', '25', 'N1'],
     sorted(k for k, v in taken.items() if v))
if __name__ == '__main__':
    close()
