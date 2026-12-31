#!/usr/bin/env python3
"""lifetimes.py: the lifetimes of the b hadrons, from the published coefficients of four sources (the paper's Sec.
Decays). It computes the five numbers of theory/borrowed.py for them, with their slopes and errors.

The expansion in 1/m_b is linear in its matrix elements. We take the latest evaluation of each quantity, carry it to
our own |V_cb|, m_b, m_c, and alpha_s, and replace the matrix elements from data by those of lattice QCD. The three
ratios to the B0 include the Darwin term of lattice QCD, and for the lifetime of the B0, theory/hadrons.py adds it.
The errors here are those of the sources at our values, and those in theory/borrowed.py are larger by up to a tenth.
The program ends with 1 if a value differs from the one in theory/borrowed.py by more than one part in ten thousand.
  tau(B0)        egner2025: the width at next-to-next-to-leading order; the spin term at its next order, channel
                 by channel (arXiv:2408.06767, 2503.18775, 1405.5072)
  tau(B+)/tau0   moretti2026, and a term of the next power, -0.007
  tau(B_s)/tau0  egner2025, with the ratio of the hyperfine splittings for the spin term
  tau(L_b)/tau0  lenz2026, with the four-quark element from the sum rule in the limit of a heavy quark
  tau(B_c)       dulibic2026, with the decay of its b quark carried as that of the B0
"""
import sys
from math import exp, hypot, log, pi, sqrt
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE))
from theory import borrowed
from theory.solution import Solution

ZETA3 = 1.2020569031595942
M_Z, M_W, M_TAU = 91.1876, 80.37, 1.77686  # in GeV; they only set scales
VUB_VCB = 0.08887  # the share of b -> u, half a percent of the width

# --- the published evaluations, each with its own masses and couplings, in GeV and 1/ps
WIDTH = dict(G=.636, up=.028, down=.037, kinetic=4.573, mb=4.216, mc3=.9847, als=.1180, vcb=.04197, G0=.1223,
             a0=5.997, a1=1.864 + 14.88 - 22.17, a2=30.67 + 216.8 - 220.8 - 36.59, mupi=.454, muG=.274)
PLUS = dict(r=1.072, error=.024, tau=1.638, mb=4.163, mc3=.993, als=.1180, vcb=.04159)
PLUS_NEXT = dict(r=-.007, share=.20, tau=1.638, vcb=.04145)
STRANGE = dict(r=1.0131, error=.0074, G=.6579, G_spin=.6596, spin=.043, by_spin=.321 - .274)
LAMBDA = dict(r=.956, error=.013, G=.683, four=-.0132, four_error=hypot(.0022, .0040), L1=-.139, darwin=.031)
CHARMED = dict(b=.59, c=1.48, c_darwin=1.25, weak=.13 + .04, pauli=-.08, vcb=.04197, had=.022, scale=.047,
               c_lead=1.01 + .32 + .37)
KINETIC, SPIN, DARWIN = -.14, -.24, -1.35  # the width's slopes in the three matrix elements, over G0
BY_FOUR = -(10.6 + 5.04)  # that of the Lambda_b in its four-quark element
# --- the matrix elements that we use: lattice QCD, and a sum rule
LATTICE = dict(mupi=.321, muG=.253)
SUM_RULE = (-.177, .068)
B, B_STAR, B_S, B_S_STAR = 5.27966, 5.32475, 5.36693, 5.4154


# --- alpha_s/pi and masses, four and three loops, with the bottom's step at m_b(m_b)
def flow(nf):
    b = ((11 - 2*nf/3)/4, (102 - 38*nf/3)/16, (2857/2 - 5033*nf/18 + 325*nf**2/54)/64,
         (149753/6 + 3564*ZETA3 - (1078361/162 + 6508/27*ZETA3)*nf + (50065/162 + 6472/81*ZETA3)*nf**2
          + 1093/729*nf**3)/256)
    g = (1.0, (202/3 - 20*nf/9)/16, (1249 - (2216/27 + 160/3*ZETA3)*nf - 140/81*nf**2)/64)

    def slope(y):  # of (a, ln m) in ln mu^2
        a = y[0]
        return np.array([-a*a*(b[0] + a*(b[1] + a*(b[2] + a*b[3]))), -a*(g[0] + a*(g[1] + a*g[2]))])
    return slope


def carried(nf, a, mu0, mu1, steps=120):
    """(a, ln of the mass over its value at mu0) at mu1."""
    f, y, h = flow(nf), np.array([a, 0.0]), 2*log(mu1/mu0)/steps
    for _ in range(steps):
        k1 = f(y)
        k2 = f(y + h/2*k1)
        k3 = f(y + h/2*k2)
        y = y + h/6*(k1 + 2*k2 + 2*k3 + f(y + h*k3))
    return y


class Strong:
    def __init__(self, als, mb):
        self.mb = mb
        self.a5b = carried(5, als/pi, M_Z, mb)[0]
        self.a4b = self.a5b*(1 + 11/72*self.a5b**2)

    def a5(self, mu):
        return carried(5, self.a5b, self.mb, mu)[0]

    def a4(self, mu):
        return carried(4, self.a4b, self.mb, mu)[0]

    def mass(self, m, mu0, mu1):
        return m*exp(carried(4, self.a4(mu0), mu0, mu1)[1])

    def own_mass(self, m, mu0):
        """m(m) from m(mu0)."""
        out = 1.27
        for _ in range(12):
            out = self.mass(m, mu0, out)
        return out

    def wilson(self, mu):
        """the two coefficients of the weak four-quark operators, leading logarithms."""
        ratio = self.a5(M_W)/self.a5(mu)
        return ratio**(6/23), ratio**(-12/23)


# --- the free quark's decay, with every mass
NODES, WEIGHTS = np.polynomial.legendre.leggauss(80)


def phase_space(m1, m2, m3):
    """the width of b -> 1 2 3 over its massless limit, masses over that of the b."""
    low, high = (m1 + m2)**2, (1 - m3)**2
    t = (NODES + 1)*pi/4  # x = low + (high - low) sin^2 t removes the square roots at both ends
    x = low + (high - low)*np.sin(t)**2
    def root(a, b, c):
        return np.sqrt(np.maximum(a*a + b*b + c*c - 2*(a*b + a*c + b*c), 0))
    y = (1 + m3**2 - x)*(x - m1**2 - m2**2)*root(x, m1**2, m2**2)*root(1, x, m3**2)/x
    return 12*float(np.sum(WEIGHTS*pi/4*y*(high - low)*np.sin(2*t)))


def free_decay(x, tau, plus, minus):
    """(all channels, those of b -> c apart), over the massless width of one."""
    c1, c2 = (plus + minus)/2, (plus - minus)/2
    colors = 3*(c1*c1 + c2*c2) + 2*c1*c2
    apart = dict(ud=colors*phase_space(x, 0, 0), cs=colors*phase_space(x, 0, x), light=2*phase_space(x, 0, 0),
                 tau=phase_space(x, tau, 0))
    up = 2 + phase_space(0, tau, 0) + colors*(1 + phase_space(0, 0, x))
    return sum(apart.values()) + VUB_VCB**2*up, apart


# the spin term at its next order, over the channel's leading rate, at muG = 0.35 GeV^2
_LEPTONS = -.107*2*.35/(2*4.7**2)/.432
SPIN_NEXT = dict(ud=.028/1.418, cs=.0016/.3434, light=_LEPTONS, tau=_LEPTONS)


def kinetic_mass(mb, als):
    """the kinetic mass of the b at 1 GeV, three loops: arXiv:2011.11655, Eq. (82), option B."""
    return 4.526 + 18/16*(mb - 4.163) + 8*(als - .1179)


def order(place, a):
    return place['a1']*a + place['a2']*a*a


def lifetimes(als, mb, mc, vcb, charm=None):
    """({name: value}, {name: error}, the parts of the width of the B0); charm: the mass at which the decay of the
    charm quark in the B_c is taken."""
    W, qcd, there = WIDTH, Strong(als, mb), Strong(WIDTH['als'], WIDTH['mb'])
    kin, kin0 = kinetic_mass(mb, als), WIDTH['kinetic']
    x, x0 = qcd.mass(mc, mc, kin)/kin, there.mass(W['mc3'], 3.0, kin0)/kin0
    lead, apart = free_decay(x, M_TAU/kin, *qcd.wilson(kin))
    lead0, _ = free_decay(x0, M_TAU/kin0, *there.wilson(kin0))
    G0 = W['G0']*(vcb/W['vcb'])**2*(kin/kin0)**5
    free = G0*(W['a0']*lead/lead0 + order(W, qcd.a4(kin)))
    free0 = W['G0']*(W['a0'] + order(W, there.a4(kin0)))
    powers = (W['G'] - free0)*G0/W['G0']*(kin0/kin)**2
    ours = G0*(KINETIC*(LATTICE['mupi'] - W['mupi']) + SPIN*(LATTICE['muG'] - W['muG']))
    spin = G0*sum(SPIN_NEXT[k]*apart[k] for k in apart)*LATTICE['muG']/.35
    G = free + powers + ours + spin
    by_G0 = G0/W['G0']*(kin/kin0)**-3
    # B+: the interference of its two light quarks
    P, moretti = PLUS, Strong(PLUS['als'], PLUS['mb'])
    z, z0 = (qcd.mass(mc, mc, mb)/mb)**2, (moretti.mass(P['mc3'], 3.0, P['mb'])/P['mb'])**2
    by = (vcb/P['vcb'])**2*(mb/P['mb'])**2*((1 - z)/(1 - z0))**2
    # the relative change by the coefficients of the colored operators. The leading order is not precise enough for
    # this step, so its size enters the error alone
    colors = sum(c*c for c in qcd.wilson(mb))/sum(c*c for c in moretti.wilson(P['mb'])) - 1
    later = PLUS_NEXT['r']/PLUS_NEXT['tau']*(vcb/PLUS_NEXT['vcb'])**2*kin/kin0
    plus = (P['r'] - 1)/P['tau']*by + later
    plus_error = hypot(P['error']/P['tau']*by, PLUS_NEXT['share']*later, colors*(P['r'] - 1)/P['tau']*by)
    # B_s
    S, ratio = STRANGE, (B_S_STAR**2 - B_S**2)/(B_STAR**2 - B**2)
    strange = ((S['r'] - 1)*S['G'] + S['spin']*S['G_spin']*(LATTICE['muG']*(ratio - 1) - S['by_spin']))*by_G0
    # Lambda_b: its four-quark element, and the Darwin term that depends on it
    L, turned = LAMBDA, SUM_RULE[0]/LAMBDA['L1']
    both = W['G0']*(BY_FOUR*L['four'] + DARWIN*L['darwin'])
    lam = ((L['r'] - 1)*L['G'] + W['G0']*SPIN*(LATTICE['muG'] - W['muG']) - both*(turned - 1))*by_G0
    each = both/L['four']
    lam_error = by_G0*sqrt((L['error']*L['G'])**2 - (each*L['four_error'])**2
                           + (each*SUM_RULE[1]*L['four']/L['L1'])**2)
    # B_c
    C, heavier = CHARMED, mc/(charm or mc)
    Gc = (C['b']*free/free0 + C['weak']*(vcb/C['vcb'])**2 + C['c']*heavier**5 + C['c_darwin']*heavier**2
          + C['pauli'])
    # the next order of its series in 1/m_c, estimated as the square of the last one over the first
    unknown = C['c_darwin']**2/C['c_lead']

    all_in = G + G0*DARWIN*borrowed.TABLE['darwin'].value

    def ratio(d):
        return all_in/(all_in - d)

    def ratio_error(d, error):
        return hypot(G/(G - d)**2*error, d/(G - d)**2*W['down']*G/W['G'])
    values = dict(tauB0=1/G, rP=ratio(plus), rS=ratio(strange), rL=ratio(lam), tauBc=1/Gc)
    errors = dict(tauB0=1/(G - W['down']*G/W['G']) - 1/G, rP=ratio_error(plus, plus_error),
                  rS=ratio_error(strange, S['error']*S['G']*by_G0), rL=ratio_error(lam, lam_error),
                  tauBc=hypot(C['had'], C['scale'], 1/(Gc - unknown) - 1/Gc))
    return values, errors, dict(free=free, powers=powers, ours=ours, spin=spin, kinetic=kin)


def main():
    s = Solution()
    unit = 246.2196/s.v
    at = (s.alpha_s, s.mb*unit, s.mc*unit, abs(s.V[1, 2]))
    print('at alpha_s(M_Z) = %.7f, m_b(m_b) = %.5f, m_c(m_c) = %.5f (where v = 246.2196 GeV), |V_cb| = %.8f' % at)
    values, errors, parts = lifetimes(*at)
    print('the kinetic mass of the b: %(kinetic).4f GeV. The width of the B0 in 1/ps: %(free).4f of the free quark, '
          '%(powers)+.4f of the powers,\n%(ours)+.4f by the matrix elements of lattice QCD, %(spin)+.4f of the spin '
          "term's next order" % parts)
    h, slopes = 1e-3, {k: [] for k in values}
    for i in (1, 2, 0, 3):
        up, down = ([x*exp(sign*h) if i else x + sign*h/10 for x in at] for sign in (1, -1))
        ends = [lifetimes(*(moved[j] if j == i else at[j] for j in range(4)), charm=at[2])[0]
                for moved in (up, down)]
        for k in slopes:
            slopes[k].append((ends[0][k] - ends[1][k])/(2*h if i else 2*h/10))
    place = borrowed.PLACE_B
    from_there = (log(at[1]/246.2196/place['mb']), log(at[2]/246.2196/place['mc']), at[0] - place['als'],
                  log(at[3]/place['vcb']))
    print('\n%-7s %9s %9s   %7s %7s   slopes in ln m_b, ln m_c, alpha_s, ln |V_cb|; in theory/borrowed.py' % (
        '', 'here', 'there', 'error', 'there'))
    faults = 0
    for k, x in values.items():
        there, error = borrowed.TABLE[k].value, borrowed.TABLE[k].error
        there += sum(a*b for a, b in zip(borrowed.B_SLOPES[k], from_there))
        same = (abs(x/there - 1) < 1e-4 and errors[k] - 1e-4 < error < 1.1*errors[k]
                and all(abs(a - b) < 1e-3*max(1, abs(b)) for a, b in zip(slopes[k], borrowed.B_SLOPES[k])))
        faults += not same
        print('%-7s %9.5f %9.5f   %7.4f %7.4f   %s; %s%s' % (
            k, x, there, errors[k], error, ' '.join('%+.4f' % y for y in slopes[k]),
            ' '.join('%+.4f' % y for y in borrowed.B_SLOPES[k]), '' if same else '   DIFFERS'))
    return 1 if faults else 0


if __name__ == '__main__':
    sys.exit(main())
