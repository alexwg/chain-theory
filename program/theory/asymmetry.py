"""asymmetry: f_BL, the share of the B - L from the end of inflation that is left (the paper's Sec. Baryogenesis; the
Supplement's paragraph on the beginning's charges, p:beginning-without-inflation).

Each closing makes one unit of B - L. While the plasma cools, the neutrinos' mass term turns leptons and Higgs quanta
into their antiparticles, which erases L. The windings of the weak and of the strong field exchange B, L, and the
quarks' handedness, and the Yukawa couplings exchange handedness with Higgs quanta. The charges are followed from the
start of the hot plasma until none of these reactions matters: the densities of the three generations and of the Higgs
quanta, and, for the lepton doublets, the whole matrix in the three flavors. Couplings and masses are our own. The
rates of single reactions at a given coupling are borrowed, except that of the neutrinos' mass term, which is ours.
"""
from math import exp, log, pi, sqrt

import numpy as np
from scipy.interpolate import CubicSpline
from scipy.linalg import expm

from . import borrowed
from .borrowed import given
from .gravity import PLANCK_OVER_BIT
from .neutrinos import mass_matrix, operator_slope, with_masses
from .register import held
from .running import run_sm

COLD = 8.264e-8  # the last temperature over the first one, long after all changes of B - L
STEPS = 300
QUARKS = [kind + g for kind in 'Qud' for g in '123']
FIELDS = QUARKS + ['e1', 'e2', 'e3', 'phi']
AT = {name: i for i, name in enumerate(FIELDS)}
SIZE = len(FIELDS)
PAIRS = ((0, 1), (0, 2), (1, 2))
# states of each field: without interactions, a density is states x T^3/6 x mu/T
STATES = np.array([6.]*3 + [3.]*6 + [1.]*3 + [4.])
DOUBLET = 2.
# the B - L of one unit of each density; the leptons' matrix enters by its trace
B_MINUS_L = np.concatenate([np.full(9, 1/3), np.full(3, -1.), [0.], np.full(3, -1.), np.zeros(6)])
# the ways in which a closing makes its unit, the multiplets of spin 1/2 without gauge charge: u d d, Q Q d, and an
# antilepton with an anti-Higgs quantum (27 + 27 + 3, Sec. Baryogenesis)
WAYS = dict(udd=27, QQd=27, lepton=3)


def packed(n, L):
    """the densities and the leptons' matrix as one row of 22 real numbers."""
    return np.concatenate([n, np.diag(L).real, [L[p].real for p in PAIRS], [L[p].imag for p in PAIRS]])


def unpacked(x):
    """the inverse of packed."""
    L = np.diag(x[SIZE:SIZE + 3]).astype(complex)
    for k, (a, b) in enumerate(PAIRS):
        L[a, b] = x[SIZE + 3 + k] + 1j*x[SIZE + 6 + k]
        L[b, a] = np.conj(L[a, b])
    return x[:SIZE], L


def made(way):
    """the densities of one unit of B - L that is made in this way."""
    x = np.zeros(SIZE + 9)
    if way == 'udd':
        x[3:6], x[6:9] = 1/3, 2/3
    elif way == 'QQd':
        x[:3], x[6:9] = 2/3, 1/3
    else:
        x[SIZE:SIZE + 3], x[AT['phi']] = -1/3, -1
    return x


# --- the reactions: how each changes the densities, for given potentials ---------------------------------------
def moved_by(reaction, mu, M, K):
    """(change of the densities, change of the leptons' matrix) by one reaction at rate one, for the potentials
    mu/T of the fields and M/T of the lepton doublets; K is the neutrinos' mass matrix."""
    dn, dL, higgs = np.zeros(SIZE), np.zeros((3, 3), complex), mu[AT['phi']]
    if reaction == 'weak windings':  # three doublets of quarks and one of leptons from each generation
        excess = 3*mu[:3].sum() + np.trace(M).real
        dn[:3] -= 3*excess
        dL -= excess*np.eye(3)
    elif reaction == 'strong windings':  # two left-handed and two right-handed quarks from each generation
        excess = 2*mu[:3].sum() - mu[3:9].sum()
        dn[:3] -= 2*excess
        dn[3:9] += excess
    elif reaction == 'neutrinos':  # two leptons into two anti-Higgs quanta, and a lepton into an antilepton
        excess = M.T@K + K@M + 2*higgs*K
        W = K.conj().T@excess
        dL -= (W + W.conj().T)/2
        dn[AT['phi']] -= np.trace(W).real
    elif reaction[0] == 'e':  # a lepton changes its handedness
        a = int(reaction[1]) - 1
        P = np.zeros((3, 3))
        P[a, a] = 1
        excess = M - (mu[AT[reaction]] + higgs)*np.eye(3)
        dL -= (P@excess + excess@P)/2
        dn[AT[reaction]] += excess[a, a].real
        dn[AT['phi']] += excess[a, a].real
    else:  # a quark changes its handedness
        left, sign = AT['Q' + reaction[1]], -1 if reaction[0] == 'u' else 1
        excess = mu[left] - mu[AT[reaction]] - sign*higgs
        dn[left] -= excess
        dn[AT[reaction]] += excess
        dn[AT['phi']] += sign*excess
    return dn, dL


def as_matrix(reaction, K):
    """moved_by as a matrix on the 22 potentials."""
    rows = [packed(*moved_by(reaction, *unpacked(unit), K)) for unit in np.eye(SIZE + 9)]
    return np.array(rows).T


# --- the rate of the neutrinos' mass term ---------------------------------------------------------------------
def scattering_rate(m, n=48, end=60.0):
    """the rate of l l -> phi* phi* and l phi -> l* phi*, with quantum statistics and Higgs quanta of mass m T, over
    3/(2 pi^5), its value for classical massless particles. For a given energy and momentum, the integrals over the
    two particles on each side of the reaction are logarithms, and two integrals are left."""
    def fermi(z):
        return -np.log1p(np.exp(-z))

    def bose(z):
        return np.log(-np.expm1(-z))

    def nodes(k):
        x, w = np.polynomial.legendre.leggauss(k)
        return (x + 1)/2, w/2
    (u, wu), (z, wz) = nodes(n), nodes(n + 1)
    a, wa = end*u[:, None]**2, 2*end*(u*wu)[:, None]
    # two leptons meet: s = 4 a b, with energy a + b and momentum a - b
    low = np.minimum(m*m/a, a)
    b, wb = low + (a - low)*z**2, 2*(a - low)*z*wz
    energy, momentum = a + b, a - b
    slower = np.sqrt(np.maximum(1 - m*m/(a*b), 0))
    leptons = momentum - 2*(fermi(a) - fermi(b))
    quanta = momentum*slower + 2*(bose((energy + momentum*slower)/2) - bose((energy - momentum*slower)/2))
    f = 1/np.expm1(energy)
    meet = np.sum(wa*wb*24*a*b*f*(1 + f)*leptons*quanta)
    # a lepton gives the energy a - c and the momentum a + c to a Higgs quantum: t = -4 a c
    c, wc = end*z**2, 2*end*z*wz
    given_on, k = a - c, a + c
    first = (k*np.sqrt(1 + m*m/(a*c)) - given_on)/2
    lepton = (np.log1p(np.exp(-c)) - np.log1p(np.exp(-a)))/np.expm1(given_on)
    quantum = (bose(first + given_on) - bose(first))/-np.expm1(-given_on)
    turn = np.sum(wa*wc*96*a*c*lepton*quantum)
    return (4*meet + 2*turn)/(256*pi**5)/(3/2/pi**5)


# --- the plasma, and the charges in it ------------------------------------------------------------------------
class Plasma:
    """the reactions' rates over the expansion rate at every temperature T, for one solution of the theory."""

    def __init__(self, s, temperature):
        self.s, self.start = s, temperature*s.Ma
        top, end = s.Mt/s.G, s.Ma/s.G
        self.couplings = run_sm(s.y, top, end, dense=True).sol
        self.hubble = PLANCK_OVER_BIT*s.Ma/(pi*sqrt(given.g_energy/90))  # H = T^2 over this
        t = np.linspace(log(top), log(end), 120)
        running = CubicSpline(t, [operator_slope(self.couplings(2*x)) for x in t]).antiderivative()
        # the operator at a scale over the neutrinos' masses, in 1/(energy)^2, from its matching at low energy
        at_bit = 2/(s.nu['vev']**2*s.nu['running']*s.nu['matching'])
        self.operator = lambda mu: at_bit*exp(running(log(mu/s.G)) - running(log(end)))
        K = mass_matrix(s.nu['scale'], s.nu['kappa'])
        if held('dm21', 'dm31'):
            K = with_masses(K, s.nu_masses)
        r = s.ratios_for_others()
        strange, charm = 1/r['bs'], r['cs']/(r['bs']*r['tb'])
        self.lighter = dict(d3=1, d2=strange, d1=strange/r['sd'], u3=1, u2=charm,
                            u1=charm*r['ud']/(r['cs']*r['sd']), e3=1, e2=s.muon/s.m_tau, e1=1/s.m_tau)
        self.matrices = {k: as_matrix(k, K) for k in ('weak windings', 'strong windings', 'neutrinos',
                *self.lighter)}
        m = np.linspace(0, 0.6, 13)
        self.scattering = CubicSpline(m, [scattering_rate(x) for x in m])

    def at(self, T):
        """(the rate of every reaction over the expansion rate, the capacities of the fields, that of the lepton
        doublets) at the temperature T. A density is its capacity times T^3/6 times mu/T."""
        y = self.couplings(2*log(pi*T/self.s.G))
        gY, g2, g3, yt, yb, ya, quartic = 0.6*y[0], *y[1:]
        m = sqrt(3*g2/16 + gY/16 + yt/4 + quartic/2)  # the Higgs quanta's mass from the plasma, over T
        fields, doublet = borrowed.capacities(gY, g2, g3, yt, quartic, m)
        weak, strong = borrowed.winding_rates(g2, g3, m)
        down, up, lepton = borrowed.handedness_rates(gY, g2, g3, yt)
        per = self.hubble/T
        rates = {'weak windings': 3*weak*per, 'strong windings': 3*strong*per,
                 'neutrinos': 6*3/2/pi**5*self.scattering(m)*given.scattering_next
                              * (T*self.operator(pi*T))**2*per}
        for name, part in self.lighter.items():
            rate, coupling = {'d': (down, yb), 'u': (up, yt), 'e': (lepton, ya)}[name[0]]
            rates[name] = 6*rate*coupling*part**2*per
        return rates, STATES*fields, DOUBLET*doublet


def left_of_each(s, temperature, steps=STEPS):
    """what is left of a unit made in each way, when the plasma starts at this temperature, given over M_a. The last
    charge is a sum over the first ones, and its weights are carried backward in time."""
    plasma = Plasma(s, temperature)
    x = np.linspace(log(plasma.start), log(plasma.start*COLD), steps + 1)
    weights = B_MINUS_L.copy()
    for before, after in zip(x[:-1][::-1], x[1:][::-1]):
        rates, fields, doublet = plasma.at(exp((before + after)/2))
        potentials = np.concatenate([1/fields, np.full(9, 1/doublet)])
        change = sum(rates[k]*matrix for k, matrix in plasma.matrices.items())
        weights = weights@expm((before - after)*change*potentials)
    return {way: float(weights@made(way)) for way in WAYS}


def share_left(s, temperature, steps=STEPS):
    """f_BL: the mean over the ways in which a unit is made, each multiplet with the same weight."""
    left = left_of_each(s, temperature, steps)
    return sum(n*left[way] for way, n in WAYS.items())/sum(WAYS.values())
