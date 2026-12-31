"""Sec. S41, Lemma "One insertion in a nucleon": which weak isospins the operators of a nucleon have, in whole numbers.

One generation: the left-handed quark L (a spinor of the first half of the Lorentz group, a weak doublet, Y = 1/6), and
the right-handed quarks u and d (spinors of the second half, weak singlets, Y = 2/3 and -1/3). Of three quarks, we take
every choice of modes without repetition, which is the exchange sign, and read the multiplicities of the color singlets
off the weights. Spins, isospins, and hypercharges are kept as whole numbers: 2j, 2T, 6Y.
"""
from collections import Counter
from itertools import combinations, product

from ledger import close, same

HERE = 'least-operators'
COLOR = [(1, 0), (-1, 1), (0, -1)]                       # the weights of the 3 of SU(3)
WEYL = [((0, 0), 1), ((-2, 1), -1), ((1, -2), -1), ((-3, 0), 1), ((0, -3), 1), ((-2, -2), -1)]
HALVES = {'L': (1, 0), 'u': (0, 1), 'd': (0, 1)}        # 2j under the two halves of the Lorentz group
Y6 = {'L': 1, 'u': 4, 'd': -2}


def weights(j2):
    return range(j2, -j2 - 1, -2)


def modes(kind, conjugate=False):
    """(color, twice the weights under the two halves and under the weak SU(2), 6Y) of each mode of a quark"""
    halves, sign = HALVES[kind][::-1] if conjugate else HALVES[kind], -1 if conjugate else 1
    return [((sign*c[0], sign*c[1]), a, b, w, sign*Y6[kind]) for c in COLOR for a in weights(halves[0])
            for b in weights(halves[1]) for w in weights(1 if kind == 'L' else 0)]


def several(kind, k, conjugate=False):
    """the weights of k like quarks, with their numbers"""
    out = Counter()
    for chosen in combinations(modes(kind, conjugate), k):
        out[(sum(m[0][0] for m in chosen), sum(m[0][1] for m in chosen))
            + tuple(sum(m[i] for m in chosen) for i in range(1, 5))] += 1
    return out


def together(*parts):
    out = Counter({(0,)*6: 1})
    for part in parts:
        new = Counter()
        for (x, n), (y, m) in product(out.items(), part.items()):
            new[tuple(a + b for a, b in zip(x, y))] += n*m
        out = new
    return out


def spinors(counts):
    """{(2j, 2j', 2T, 6Y): number} of the color singlets that are one Lorentz spinor"""
    singlet = Counter()
    for x, n in counts.items():
        for root, sign in WEYL:
            if x[:2] == root:
                singlet[x[2:]] += sign*n
    out = {}
    for x in singlet:
        if sorted(x[:2]) == [0, 1] and x[2] >= 0:
            n = sum((-1)**sum(s)*singlet.get(tuple(a + 2*b for a, b in zip(x[:3], s)) + x[3:], 0)
                    for s in product((0, 1), repeat=3))
            if n:
                out[x] = n
    return out


def three(k):
    """the spinors of k left-handed quarks and 3 - k right-handed ones"""
    total = Counter()
    for u in range(4 - k):
        total.update(together(several('L', k), several('u', u), several('d', 3 - k - u)))
    return spinors(total)


doublet, singlets = {(1, 0, 1, 3): 1}, {(0, 1, 0, 6): 1, (0, 1, 0, 0): 1}
for k in (3, 1):
    same(HERE, 'left-handed, with %d left-handed quarks: one weak doublet, Y = 1/2' % k, doublet, three(k))
for k in (2, 0):
    same(HERE, 'right-handed, with %d left-handed quarks: two weak singlets, Y = 1 and 0' % k, singlets, three(k))

# one more pair, that of color's condensate, or that of a right-handed quark and a left-handed one
pair, quartet = Counter(), Counter()
for r in 'ud':
    pair.update(together(several('L', 3), several('L', 1, True), several(r, 1)))
    for s in 'ud':
        quartet.update(together(several('L', 3), several(r, 1), several(s, 1, True)))
same(HERE, 'left-handed, with one pair of the condensate: weak isospins', [0, 1, 2], sorted(
    {x[2]/2 for x in spinors(pair) if x[:2] == (1, 0)}))
same(HERE, 'right-handed, with one pair: weak isospins', [0.5, 1.5], sorted(
    {x[2]/2 for x in spinors(quartet) if x[:2] == (0, 1)}))
close()
