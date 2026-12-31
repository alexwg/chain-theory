"""masses: the muon, the tau, and the parts of the quarks' masses and of the vev (the paper's Secs. Mass, Charged
leptons, Quarks, and Higgs): the clouds of photons and of weak bosons, the scale at which a count is taken, and the
vev that the decay of a muon measures."""
from math import exp, log, pi, sqrt

import numpy as np
from scipy.integrate import quad

from . import borrowed
from .borrowed import Z3, given
from .counts import ALPHA, LEPTON, PROTON
from .register import out
from .running import CF, K1, V_FIT, beta_qcd, gamma_qcd

# --- the charged leptons
def pairs_below(Q, m):
    """the polarization of the pairs of a lepton of mass m that lie below Q, one loop."""
    if Q <= 2*m:
        return 0.0
    f = lambda u: (1 + 2*m*m*exp(-u))*sqrt(max(0.0, 1 - 4*m*m*exp(-u)))
    return ALPHA/(3*pi)*quad(f, log(4*m*m), 2*log(Q), epsabs=1e-12, epsrel=1e-11, limit=300)[0]


def electron_pairs(Q):
    """the electron's pairs at Q >> m_e, one and two loops."""
    return ALPHA/(3*pi)*(2*log(Q) - 5/3) + (ALPHA/pi)**2*(0.5*log(Q) + Z3 - 5/24)


def muon():
    """m_mu/m_e = (963/67)^2 exp[3 a_eff(m_mu)/8 pi] (eq:muon), with a_eff screened by the electron's pairs."""
    m = (LEPTON[1]/LEPTON[0])**2
    for _ in range(40):
        m = (LEPTON[1]/LEPTON[0])**2*exp(3/8*ALPHA/(1 - electron_pairs(m))/pi)
    return m

MUON = out('m_mu', muon())
ALPHA_AT_MUON = ALPHA/(1 - electron_pairs(MUON))


def kernel(t):
    """the weight W(t) of the photon's modes at k^2 = t M^2 in the one-photon mass shift of a body of mass M:
    dM/M = (3 alpha/2 pi) int dlnk W, with int (W - theta) dlnk = 1/4."""
    return 1 - 4/(3*t) + 10/(3*t*t) if t > 1e4 else t/3*((2 - t)*(sqrt(1 + 4/t) - 1)/2 + 1)


def spacelike(k, m):
    """one-loop polarization of a lepton of mass m at -k^2, over alpha/3 pi."""
    z = 4*m*m/k/k
    if z > 400:
        return k*k/(5*m*m)
    r = sqrt(1 + z)
    return -5/3 + z + (1 - z/2)*r*log((r + 1)**2/z)


def by_kernel(D, M, pts):
    """the shift of ln(M_tau/M_mu) by a polarization D(k), given over alpha/3 pi: the modes of the photon that the
    cloud of the tau holds and that of the muon does not."""
    f = lambda l: (kernel(exp(2*l)/M**2) - kernel(exp(2*l)/MUON**2))*D(exp(l))
    e = sorted([log(1e-3), log(MUON), log(M), log(2e8)] + [log(p) for p in pts])
    return (1.5*ALPHA/pi*ALPHA/(3*pi)*sum(quad(f, a, b, epsabs=1e-9, epsrel=1e-9, limit=300)[0]
                                          for a, b in zip(e, e[1:])))


def tau(hadrons=None, step=(0.0, 0.0, 0.0)):
    """m_tau/m_e (eq:taupred): the ratio (3969/963)^2 of two running masses (eq:ratio), converted into that of the
    pole masses to the second order of QED, with the third order of the electron's pairs, less the hadrons' share.
    hadrons=0 leaves this share out; step: see hadron_share_of_tau."""
    M, r = (LEPTON[2]/LEPTON[0])**2, (LEPTON[2]/LEPTON[1])**2
    for _ in range(12):
        x = (log(r) - 1.5*ALPHA/pi*log(M/MUON) - 3*(ALPHA/(4*pi))**2*log(M/MUON)
             + sum(by_kernel(lambda k: spacelike(k, m), M, (0.5*m, 2*m, 8*m)) for m in (1.0, MUON, M)))
        x -= (1.5*ALPHA/pi*quad(lambda t: (electron_pairs(exp(t)) + pairs_below(exp(t), MUON))**2, log(MUON),
                                log(M))[0])
        new = MUON*exp(x)
        if abs(new/M - 1) < 1e-12:
            break
        M = new
    return M - (hadron_share_of_tau(M, step) if hadrons is None else hadrons)


def hadron_share_of_tau(M, step=(0.0, 0.0, 0.0)):
    """delta_had: the polarization of lattice QCD in the modes of the photon that the cloud of the tau holds and that
    of the muon does not. Momenta are in nucleon masses. step = (bend, change with the light quarks, change with the
    strange quark) carries the result to our own quarks."""
    bend, ud, st = step
    u = given.mN_t0*(1 + bend)/PROTON
    per = 3*pi/ALPHA
    D = lambda k: (12*pi**2*borrowed.hvp_form(k*u) + per*sum(x*k*k/(k*k + (c*PROTON)**2)
            for x, c in zip((ud, st), borrowed.SOFT)))
    return -M*by_kernel(D, M, (0.1*M, 0.4*M, sqrt(borrowed.HVP_END)*borrowed.HVP_GEV/u, 100*MUON, 100*M))


# --- the quarks: the scale at which their counts are taken, and their clouds
def mass_over_count(a):
    """the MS-bar mass where the coupling is a = alpha_s/pi, over the count (eq:quarkscale). The count is M
    (S/C_F)^(4/9), with M = lim m alpha_s^(-4/9) the invariant mass and S = 1 - alpha(0) the chance of a gluon where
    the color cloud ends, C_F alpha_s + alpha(0) = 1."""
    b, g = beta_qcd(3), gamma_qcd(3)
    r = g[0]/b[0]
    S = 1 - ALPHA
    I = quad(lambda x: (sum(c*x**k for k, c in enumerate(g))/sum(c*x**k for k, c in enumerate(b)) - r)/x, 0, a,
             epsrel=1e-11)[0]
    return (CF*pi*a/S)**r*exp(I)


class Photon:
    """the photon's running of quark masses, one loop with the alpha alpha_s and alpha^2 terms, anchored at
    1/alpha-hat(M_Z)."""

    def __init__(self, q, inv_aZ, MZ, MW, m_tau, lo, hi):
        self.q, self.th = q, sorted([q.mc, q.mb, m_tau, MW, q.mt])
        self.quarks = ((0, 2/3), (0, 1/3), (0, 1/3), (q.mc, 2/3), (q.mb, 1/3), (q.mt, 2/3))
        self.m_tau, self.MW = m_tau, MW
        # alpha_s/pi
        grid = np.linspace(log(lo), log(hi), 160)
        a = np.array([q.a(exp(x)) for x in grid])
        self.as_pi = lambda mu: float(np.interp(log(mu), grid, a))
        x, y = np.linspace(log(lo), log(hi), 1201), np.zeros(1201)
        i0 = int(np.searchsorted(x, log(MZ)))
        y[i0] = inv_aZ + self.slope(MZ, inv_aZ)*(x[i0] - log(MZ))
        for i in range(i0, 1200):
            y[i+1] = self.rk(x[i], x[i+1], y[i])
        for i in range(i0, 0, -1):
            y[i-1] = self.rk(x[i], x[i-1], y[i])
        self.inv = lambda mu: float(np.interp(log(mu), x, y))

    def content(self, mu):
        return (2 + (mu > self.m_tau), sum(3*Q*Q for m, Q in self.quarks if mu > m),
                sum(3*Q**4 for m, Q in self.quarks if mu > m), 7*(mu > self.MW))

    def slope(self, mu, inv):
        l, q2, q4, w = self.content(mu)
        return -(4/3*(l + q2*(1 + self.as_pi(mu))) + (l + q4)/(pi*inv) - w)/(2*pi)

    def rk(self, x0, x1, y):
        h = x1 - x0
        k1 = self.slope(exp(x0), y)
        k2 = self.slope(exp(x0 + h/2), y + h/2*k1)
        return y + h*k2

    def lnm(self, m0, m1, Q):
        """ln m(m1)/m(m0) for a quark of charge Q."""

        def g(x):
            mu = exp(x)
            a = 1/self.inv(mu)/(4*pi)
            l, q2, _, _ = self.content(mu)
            return -2*(3*Q*Q*a + 4*Q*Q*self.as_pi(mu)/4*a + 1.5*Q**4*a*a - 10/3*Q*Q*a*a*(l + q2))
        s = 1 if m1 > m0 else -1
        lo, hi = min(m0, m1), max(m0, m1)
        e = [lo] + [t for t in self.th if lo < t < hi] + [hi]
        xg, wg = np.polynomial.legendre.leggauss(8)
        total = 0.0
        for A, B in zip(e[:-1], e[1:]):
            A, B = log(A*(1 + 1e-9)), log(B*(1 - 1e-9))
            total += 0.5*(B - A)*sum(w*g(0.5*(A + B) + 0.5*(B - A)*x) for x, w in zip(xg, wg))
        return s*total


def weak_cloud(m, partner, Q, T3, mu, MW, MZ, MH, v, s2):
    """the one-loop weak cloud of a fermion's MS-bar mass at mu, without photon, gluon, and tadpole, in Feynman gauge
    (Denner 1993)."""
    k = MW**2/(pi*v*v)*s2/(4*pi)
    s, c = sqrt(s2), sqrt(1 - s2)

    def B(m1, m2):
        """(B0, B1) at the scale mu, exactly: the integrand is the logarithm of a quadratic with roots r."""
        r = np.roots(np.array([m*m, m2**2 - m1**2 - m*m, m1**2], complex)) + 1e-300j
        L = log(m*m/mu**2)
        # the integral of x^n ln(x - z) for a distant root
        far = lambda z, n: np.log(-z)/(n + 1) - sum(1/(k*z**k*(k + n + 1)) for k in range(1, 9))
        i0 = sum(far(z, 0) if abs(z) > 100 else (1 - z)*np.log(1 - z) + z*np.log(-z) - 1 for z in r).real
        i1 = sum(far(z, 1) if abs(z) > 100 else (1 - z*z)/2*np.log(1 - z) + z*z/2*np.log(-z) - 0.25 - z/2
                 for z in r).real
        return -(L + i0), 0.5*L + i1
    B0, B1 = (lambda m1, m2: B(m1, m2)[0]), (lambda m1, m2: B(m1, m2)[1])
    gp, gm, x, y, q = -(s/c)*Q, (T3 - s2*Q)/(s*c), (m/MW)**2, (partner/MW)**2, 1/(2*s2)
    Z = 0.5*(gm**2 + gp**2)*(2*B1(m, MZ) + 1) + gp*gm*(4*B0(m, MZ) - 2)
    H = 0.5*q*x*B1(m, MH) - 0.5*q*x*B0(m, MH)
    G0 = 0.5*q*x*B1(m, MZ) + 0.5*q*x*B0(m, MZ)
    W = 0.5*q*(2*B1(partner, MW) + 1)
    G = 0.5*q*(y + x)*B1(partner, MW) + q*y*B0(partner, MW)
    return k*(Z + H + G0 + W + G)


# --- the vev
# the masses and the coupling at which the borrowed vev holds, in the unit of the fits
TOP_REF, HIGGS_REF, ALPHA_S_REF = borrowed.REF_TOP, borrowed.REF_HIGGS, borrowed.REF_ALPHA


def higgs_in_vev(Mh, MW):
    """the Higgs boson's part of the W's self-energy at zero momentum, in Landau gauge, over M_W^2 and up to a
    constant, at the reference scale, one loop."""
    h, W, g2 = Mh**2, MW**2, 4*MW**2/V_FIT**2
    f = lambda x: x*log(x/TOP_REF**2)
    return -K1*(h/(2*V_FIT**2) + 0.75*g2*(f(h) - f(W))/(h - W))


def landau_vev(Mt, Mh, MW, als=ALPHA_S_REF):
    """the MS-bar vev at the reference scale over that of G_F: the borrowed one, carried to our top and Higgs boson at
    fixed G_F."""
    top = lambda M: 3*M*M/(8*pi**2*V_FIT**2)*(log(M*M/TOP_REF**2) - 0.5)
    return (given.landau_vev*(1 + 0.5*given.landau_slope*(top(Mt) - top(TOP_REF))
                              + 0.5*(higgs_in_vev(Mh, MW) - higgs_in_vev(HIGGS_REF, MW))
                              - 0.0049*(als - ALPHA_S_REF)))
