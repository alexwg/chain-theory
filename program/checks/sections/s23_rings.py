"""Sec. S23, Reactions: hydrogen molecules that trade partners in a regular ring.

The electrons are exact in two small bases, STO-3G with one function on each atom and 6-31G with two. The matrix
elements are the closed forms for s functions, and the ground state is the least eigenvalue over all determinants. It
takes two minutes.
"""
import itertools
import math

import numpy as np
from scipy.optimize import minimize_scalar
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import LinearOperator, eigsh
from scipy.special import erf

from ledger import close, row

KCAL = 627.5094740631  # kcal/mol in a hartree
# (exponent, coefficient) of each function's Gaussians
STO_3G = [[(3.42525091, 0.15432897), (0.62391373, 0.53532814), (0.16885540, 0.44463454)]]
G6_31 = [[(18.73113696, 0.03349460), (2.825394365, 0.23472695), (0.6401216923, 0.81375733)], [(0.1612777588, 1.)]]


def boys(t):
    """the integral of exp(-t u^2) over u from 0 to 1."""
    big = np.maximum(t, 1e-12)
    return np.where(t < 1e-12, 1 - t/3, 0.5*np.sqrt(math.pi/big)*erf(np.sqrt(big)))


def integrals(atoms, basis):
    """overlaps, one-electron and two-electron matrix elements, and the protons' repulsion."""
    functions = [(np.array(x), f) for x in atoms for f in basis]
    n = len(functions)
    single = [(i, a, d*(2*a/math.pi)**0.75, x) for i, (x, f) in enumerate(functions) for a, d in f]
    owner, a, c, x = (np.array(column) for column in zip(*single))
    p = a[:, None] + a[None]
    reduced = a[:, None]*a[None]/p
    apart = ((x[:, None] - x[None])**2).sum(-1)
    K = np.exp(-reduced*apart)*c[:, None]*c[None]
    middle = (a[:, None, None]*x[:, None] + a[None, :, None]*x[None])/p[..., None]
    overlap = K*(math.pi/p)**1.5
    motion = reduced*(3 - 2*reduced*apart)*overlap
    pull = -sum(2*math.pi/p*K*boys(p*((middle - np.array(y))**2).sum(-1)) for y in atoms)
    gather = np.zeros((n, len(owner)))
    gather[owner, range(len(owner))] = 1
    # pairs of Gaussians, for the repulsion of two electrons
    keep = np.abs(K.ravel()) > 1e-14
    P, KK, M = p.ravel()[keep], K.ravel()[keep], middle.reshape(-1, 3)[keep]
    W = np.einsum('ia,jb->ijab', gather, gather).reshape(n*n, -1)[:, keep]
    q = P[:, None]*P[None]/(P[:, None] + P[None])
    apart = ((M[:, None] - M[None])**2).sum(-1)
    G = 2*math.pi**2.5/(P[:, None]*P[None]*np.sqrt(P[:, None] + P[None]))*KK[:, None]*KK[None]*boys(q*apart)
    protons = sum(1/math.dist(y, z) for y, z in itertools.combinations(atoms, 2))
    return (gather@overlap@gather.T, gather@(motion + pull)@gather.T, (W@G@W.T).reshape(n, n, n, n), protons)


_hops = {}


def hops(n, k):
    """the n^2 operators that take an electron from place q to p, on all ways to put k electrons at n places."""
    if (n, k) not in _hops:
        states = [sum(1 << i for i in c) for c in itertools.combinations(range(n), k)]
        index, found = {s: i for i, s in enumerate(states)}, []
        for p, q in itertools.product(range(n), repeat=2):
            entries = []
            for j, s in enumerate(states):
                t = s ^ (1 << q)
                if s >> q & 1 and not t >> p & 1:
                    passed = bin(t & ((1 << q) - 1)).count('1') + bin(t & ((1 << p) - 1)).count('1')
                    entries.append(((-1)**passed, index[t | 1 << p], j))
            v, r, c = zip(*entries) if entries else ((), (), ())
            found.append(csr_matrix((v, (r, c)), shape=(len(states),)*2, dtype=float))
        _hops[n, k] = found
    return _hops[n, k]


def energy(atoms, basis, up, down):
    """the ground state's energy with so many electrons of each spin, in hartree."""
    S, h, g, protons = integrals(atoms, basis)
    w, u = np.linalg.eigh(S)
    C = u/np.sqrt(w)@u.T
    h = C.T@h@C
    g = np.einsum('pi,qj,rk,sl,pqrs->ijkl', C, C, C, C, g, optimize=True)
    n = len(h)
    one = (h - 0.5*np.einsum('prrq->pq', g)).ravel()
    G = g.reshape(n*n, n*n)
    A, B = hops(n, up), hops(n, down)
    shape = A[0].shape[0], B[0].shape[0]

    def on(state):
        x = state.reshape(shape)
        moved = np.array([a@x + (b@x.T).T for a, b in zip(A, B)]).reshape(n*n, -1)
        again = (0.5*G@moved).reshape(n*n, *shape)
        total = (one@moved).reshape(shape)
        for a, b, y in zip(A, B, again):
            total = total + a@y + (b@y.T).T
        return total.ravel()

    N = shape[0]*shape[1]
    if N < 200:
        M = np.array([on(e) for e in np.eye(N)])
        return np.linalg.eigvalsh((M + M.T)/2)[0] + protons
    start = np.random.default_rng(1).normal(size=N)
    return eigsh(LinearOperator((N, N), matvec=on, dtype=float), k=1, which='SA', v0=start, tol=1e-7)[0][0] + protons


def ring(m, side):
    """m atoms at the corners of a regular polygon."""
    radius = side/2/math.sin(math.pi/m)
    return [(radius*math.cos(2*math.pi*i/m), radius*math.sin(2*math.pi*i/m), 0.) for i in range(m)]


def least(f, low, high, within):
    """the least value of f between two lengths."""
    return minimize_scalar(f, bounds=(low, high), method='bounded', options=dict(xatol=within)).fun


def barriers(basis, pairs):
    """(an atom, a molecule, the energy that tears one, {p: the energy of the ring of p molecules over them})."""
    atom = energy([(0, 0, 0)], basis, 1, 0)
    molecule = least(lambda r: energy([(0, 0, 0), (0, 0, r)], basis, 1, 1), 1., 2., 2e-3)
    over = {p: least(lambda r: energy(ring(2*p, r), basis, p, p), 1.6, 2.8, 0.05) - p*molecule for p in pairs}
    return atom, molecule, 2*atom - molecule, over


_, _, tear, over = barriers(STO_3G, (2, 3, 4, 5))
for p, printed in ((2, '1.49'), (3, '0.85'), (4, '1.79'), (5, '1.46')):
    row('reactions', 'barrier of p = %d, over the energy that tears one' % p, printed, over[p]/tear)
atom, molecule, tear, over = barriers(G6_31, (2, 3))
row('reactions', 'two molecules through a square, kcal/mol', '146', over[2]*KCAL)
row('reactions', 'three through a hexagon', '84', over[3]*KCAL)
row('reactions', 'tearing one', '97', tear*KCAL)
line = least(lambda r: energy([(0, 0, -r), (0, 0, 0), (0, 0, r)], G6_31, 2, 1), 1.4, 2.3, 2e-3)
row('reactions', 'a free atom and a molecule', '15', (line - atom - molecule)*KCAL)
close()
