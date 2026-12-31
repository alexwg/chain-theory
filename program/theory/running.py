"""running: the couplings and how they run (the paper's Sec. Couplings). QCD at five loops, the Standard Model at
three with the leading fourth, the shares of the leptons and the hadrons in the running of alpha, and the weak angle
at the bit scale. The lowest orders are computed from the gauge group and the charges of the networks. Higher loops
and the results of lattice QCD are borrowed (borrowed.py)."""
from math import exp, log, pi, sqrt

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq

from . import borrowed
from .borrowed import Z3, given
from .counts import ALPHA, PROTON
from .inputs import QUTRIT, WEAK_RESPONSE

# --- QCD: the running of the strong coupling and of the quarks' masses, and the steps between flavor numbers
# color: the adjoint, the triplet, and the generators' norm
CA, CF, TF = float(QUTRIT), (QUTRIT**2 - 1)/(2*QUTRIT), 0.5


def beta_qcd(nf):
    """d a/d ln mu^2 = -a^2 (b0 + b1 a + ...), a = alpha_s/pi: three loops from the group factors, the rest
    borrowed."""
    b0 = (11/3*CA - 4/3*TF*nf)/4
    b1 = (34/3*CA**2 - (20/3*CA + 4*CF)*TF*nf)/16
    b2 = (2857/54*CA**3 + (2*CF**2 - 205/9*CF*CA - 1415/27*CA**2)*TF*nf + (44/9*CF + 158/27*CA)*TF**2*nf**2)/64
    return (b0, b1, b2) + borrowed.beta_45(nf)


def gamma_qcd(nf):
    """d ln m/d ln mu^2 = -a (g0 + g1 a + ...), three loops from the group factors (Tarasov 1982), the rest
    borrowed."""
    g0 = 3/4*CF
    g1 = (3/2*CF**2 + 97/6*CF*CA - 10/3*CF*TF*nf)/16
    g2 = (129/2*CF**3 - 129/4*CF**2*CA + 11413/108*CF*CA**2 - (46 - 48*Z3)*CF**2*TF*nf
          - (556/27 + 48*Z3)*CF*CA*TF*nf - 140/27*CF*TF**2*nf**2)/64
    return (g0, g1, g2) + borrowed.gamma_45(nf)


def run_qcd_steps(a, mu1, mu2, nf):
    """the same as run_qcd, by steps in ln mu, for couplings near one, as at the ends of a bracket."""
    b, g = beta_qcd(nf), gamma_qcd(nf)
    f = lambda t, y: [-2*y[0]**2*sum(c*y[0]**k for k, c in enumerate(b)),
                      -2*y[0]*sum(c*y[0]**k for k, c in enumerate(g))]
    s = solve_ivp(f, (log(mu1), log(mu2)), [a, 0.0], rtol=1e-10, atol=1e-13, method='DOP853')
    return s.y[0, -1], exp(s.y[1, -1])

_GX, _GW = np.polynomial.legendre.leggauss(20)


def run_qcd(a, mu1, mu2, nf):
    """(a(mu2), m(mu2)/m(mu1)) at five loops. With u = 1/a, du/d ln mu = 2 B(1/u), B = b0 + b1 a + ..., so
    ln(mu2/mu1) and ln m are integrals over u; Newton's method finds the end."""
    if mu1 == mu2:
        return a, 1.0
    b, g = beta_qcd(nf), gamma_qcd(nf)
    L = 2*log(mu2/mu1)
    u1 = 1/a

    def poly(c, x):
        y = c[-1]
        for z in c[-2::-1]:
            y = y*x + z
        return y
    u2 = u1 + L*poly(b, a)
    for _ in range(40):
        if not 3 < u2 < 1e6 or u1 < 3:
            return run_qcd_steps(a, mu1, mu2, nf)
        h = (u2 - u1)/2
        x = 1/(u1 + h*(1 + _GX))
        w = h*_GW/poly(b, x)
        du = (L - float(w.sum()))*poly(b, 1/u2)
        u2 += du
        if abs(du) < 1e-13*abs(u2):
            break
    h = (u2 - u1)/2
    x = 1/(u1 + h*(1 + _GX))
    return 1/u2, exp(-float((h*_GW*x*poly(g, x)/poly(b, x)).sum()))


def step_a(a, nl):
    """a^(nl) from a^(nl+1) at mu = m(m): two loops from the group factors, three and four borrowed."""
    c3, c4 = borrowed.step_a_34(nl)
    return a*(1 + (2/9*CA - 13/48*CF)*TF*a**2 + c3*a**3 + c4*a**4)


def step_a_up(a, nl):
    """a^(nl+1) from a^(nl) at mu = m(m)."""
    return brentq(lambda y: step_a(y, nl) - a, 0.8*a, 1.2*a)


def step_m(a, nl):
    """m^(nl)/m^(nl+1) at mu = m(m), a in nl+1 flavors: two loops from the group factors, three and four
    borrowed."""
    c3, c4 = borrowed.step_m_34(nl)
    return 1 + 89/288*CF*TF*a**2 + c3*a**3 + c4*a**4


def flavor_step(a, nl):
    """the strict series of ln m*(nl+1)/m*(nl), over the product of its three parts, a in nl+1 flavors at m(m).
    m* = lim m alpha_s^(-g0/b0) depends on no scheme and no scale, so its step from nl to nl+1 flavors is one small
    number. Its parts, the two integrals of the running and the threshold, are large and cancel, so a series cut in
    each part alone would leave a term of the next order."""
    # power series in a, to the fourth order
    N = 4
    mul = lambda p, q: np.convolve(p, q)[:N+1]

    def ln(p):  # of a series that begins with one
        q = np.array(p, float)
        q[0] = 0
        t, r = np.eye(N+1)[0], np.zeros(N+1)
        for k in range(1, N+1):
            t = mul(t, q)
            r = r - (-1)**k*t/k
        return r
    # ln[m/(m* alpha_s^(g0/b0))]: its series, and its integral with both functions cut at five loops

    def running(nf):
        b, g = beta_qcd(nf), gamma_qcd(nf)
        r = g[0]/b[0]
        q = []
        for k in range(5):
            q.append((g[k] - sum(q[j]*b[k-j] for j in range(k)))/b[0])
        f = lambda x: (sum(c*x**k for k, c in enumerate(g))/sum(c*x**k for k, c in enumerate(b)) - r)/x
        return r, np.array([0] + [q[k]/k for k in range(1, 5)]), lambda x: quad(f, 0, x, epsrel=1e-11)[0]
    c3, c4 = borrowed.step_a_34(nl)
    d3, d4 = borrowed.step_m_34(nl)
    s = np.array([1, 0, (2/9*CA - 13/48*CF)*TF, c3, c4])
    al = np.convolve([0, 1], s)[:N+1]
    rl, low, low_all = running(nl)
    rh, high, high_all = running(nl + 1)
    part, t = np.zeros(N+1), np.eye(N+1)[0]
    for k in range(1, N+1):
        t = mul(t, al)
        part = part + low[k]*t
    whole = rl*ln(s) + part - ln([1, 0, 89/288*CF*TF, d3, d4]) - high
    down = step_a(a, nl)
    return exp(sum(c*a**k for k, c in enumerate(whole))
               - (rl*log(down/a) + low_all(down) - log(step_m(a, nl)) - high_all(a)))


def a_from_lambda3(mu_over_lambda):
    """a^(3)(mu) from Lambda3 in its usual definition, the exact integral over the five-loop beta function."""
    return brentq(lambda a: log_over_lambda3(a) - log(mu_over_lambda), 0.03, 0.3)


def log_over_lambda3(a):
    """ln(mu/Lambda3) at the coupling a^(3)(mu): the inverse of a_from_lambda3."""
    b = beta_qcd(3)
    b0, r = b[0], b[1]/b[0]
    rest = lambda a: quad(lambda x: 1/(x*x*sum(c*x**i for i, c in enumerate(b))) - 1/(b0*x*x) + r/(b0*x), 0, a,
                          epsrel=1e-10)[0]
    return 0.5*(1/(b0*a) + r/b0*log(b0*a) - rest(a))


class QCD:
    """alpha_s and quark masses, with the thresholds at the running charm, bottom, and top masses."""

    def __init__(self, mc, mb, mt, MZ, alpha_s=None, lam3=None):
        self.mc, self.mb, self.mt = mc, mb, mt
        if lam3 is not None:  # from below: Lambda3 is lattice QCD's
            self.a3c = a_from_lambda3(mc/lam3)
            self.a4c = step_a_up(self.a3c, 3)
            self.a4b = run_qcd(self.a4c, mc, mb, 4)[0]
            self.a5b = step_a_up(self.a4b, 4)
        else:
            self.a5b = run_qcd(alpha_s/pi, MZ, mb, 5)[0]
            self.a4b = step_a(self.a5b, 4)
            self.a4c = run_qcd(self.a4b, mb, mc, 4)[0]
            self.a3c = step_a(self.a4c, 3)
        self.a5t = run_qcd(self.a5b, mb, mt, 5)[0]
        self.a6t = step_a_up(self.a5t, 5)
        self.alpha_s = pi*run_qcd(self.a5b, mb, MZ, 5)[0]

    def a(self, mu):
        if mu < self.mc:
            return run_qcd(self.a3c, self.mc, mu, 3)[0]
        if mu < self.mb:
            return run_qcd(self.a4b, self.mb, mu, 4)[0]
        if mu < self.mt:
            return run_qcd(self.a5b, self.mb, mu, 5)[0]
        return run_qcd(self.a6t, self.mt, mu, 6)[0]

    def carry(self, mu0, mu1, nf1):
        """m^(nf1)(mu1)/m^(3)(mu0), for a mu0 below the charm threshold."""
        r = run_qcd(self.a(mu0), mu0, self.mc, 3)[1]/step_m(self.a4c, 3)
        if nf1 == 4:
            return r*run_qcd(self.a4c, self.mc, mu1, 4)[1]
        r *= run_qcd(self.a4c, self.mc, self.mb, 4)[1]/step_m(self.a5b, 4)
        if nf1 == 5:
            return r*run_qcd(self.a5b, self.mb, mu1, 5)[1]
        r *= run_qcd(self.a5b, self.mb, self.mt, 5)[1]/step_m(self.a6t, 5)
        return r*run_qcd(self.a6t, self.mt, mu1, 6)[1]


def pole_over_msbar(a6):
    """M_t/m_t(m_t) in QCD, a in six flavors: one loop here, two to four borrowed."""
    c = borrowed.pole_234()
    return 1 + CF*a6 + c[0]*a6**2 + c[1]*a6**3 + c[2]*a6**4 + given.pole_light


# --- the Standard Model's couplings
# The matter of one generation, as the networks give it: (colors, weak ends, hypercharge) of each field of one
# handedness, with Q = T3 + Y (prop:charge, prop:quarkcharge).
FIELDS = dict(Q=(3, 2, 1/6), u=(3, 1, 2/3), d=(3, 1, -1/3), L=(1, 2, -1/2), e=(1, 1, -1.0))
HIGGS = (1, 2, 1/2)
GENERATIONS = 3
K1 = 1/(16*pi**2)


def casimir(i, f):
    """C2 of field f under U(1), SU(2), SU(3); U(1) in the norm of a generator, 3/5 Y^2."""
    c, w, Y = f
    return (3/5*Y*Y, 3/4*(w == 2), 4/3*(c == 3))[i]


def index(i, f):
    """the index of f times its number of copies under the other groups."""
    c, w, Y = f
    return (3/5*Y*Y*c*w, 0.5*c*(w == 2), 0.5*w*(c == 3))[i]


def gauge_loops():
    """one and two loops of the gauge couplings from the group and the charges (Machacek, Vaughn 1983): d
    g_i^2/d ln mu^2 = g_i^4 [K1 b_i + K1^2 (sum_j b_ij g_j^2 - sum_f c_if y_f^2)]."""
    G2, dim = (0, 2, 3), (1, 3, 8)
    b, bb, c = np.zeros(3), np.zeros((3, 3)), np.zeros((3, 3))
    for i in range(3):
        F = [(f, index(i, f)*GENERATIONS) for f in FIELDS.values()]
        b[i] = -11/3*G2[i] + 2/3*sum(s for _, s in F) + 1/3*index(i, HIGGS)
        for j in range(3):
            bb[i, j] = ((i == j)*(-34/3*G2[i]**2) + sum(s*(2*casimir(j, f) + (i == j)*10/3*G2[i]) for f, s in F)
                        + index(i, HIGGS)*(4*casimir(j, HIGGS) + (i == j)*2/3*G2[i]))
        for k, (left, right) in enumerate((('Q', 'u'), ('Q', 'd'), ('L', 'e'))):  # yt, yb, ytau
            c[i, k] = 2/dim[i]*(casimir(i, FIELDS[left]) + casimir(i, FIELDS[right]))*FIELDS[left][0]
    drag = np.array([[3*(casimir(i, FIELDS[l]) + casimir(i, FIELDS[r])) for i in range(3)]
                     for l, r in (('Q', 'u'), ('Q', 'd'), ('L', 'e'))])
    return b, bb, c, drag

B1, B2, CY, DRAG = gauge_loops()
# y = (g1^2 in SU(5) form, g2^2, g3^2, yt^2, yb^2, ytau^2, lambda), V = lambda |H|^4, t = ln mu^2
def sm_rhs(t, y):
    """the running of all couplings: one loop, and two for the gauge couplings, from the content of the networks; the
    second loop of the Yukawa couplings and of lambda, and the third of all, are borrowed."""
    g, (yt, yb, ya), l = np.asarray(y[:3]), y[3:6], y[6]
    T = 3*yt + 3*yb + ya
    gz2, g22 = g[1] + 0.6*g[0], g[1]
    d = g*g*(K1*B1 + K1**2*(B2@g - CY@np.array([yt, yb, ya])))
    drag = DRAG@g
    dt, db, da = (yt*K1*(1.5*(yt - yb) + T - drag[0]), yb*K1*(1.5*(yb - yt) + T - drag[1]),
                  ya*K1*(1.5*ya + T - drag[2]))
    # the fourth powers of the masses as the condensate varies: three states of the W and the Z, less four of each
    # fermion
    dl = K1*(l*(12*l + 2*T - 4.5*g22 - 0.9*g[0]) + 3/16*(2*g22**2 + gz2**2) - (3*yt**2 + 3*yb**2 + ya**2))
    tt, tb, ta, tl = borrowed.sm_yukawa_two(y)
    h1, h2, h3, ht, hl = borrowed.sm_three(y)
    f1, f2, f3 = borrowed.gauge_four(y)
    h1, h2, h3 = h1 + f1, h2 + f2, h3 + f3
    a, c = K1**2, K1**3
    return [d[0] + c*g[0]**2*h1, d[1] + c*g[1]**2*h2, d[2] + c*g[2]**2*h3,
            dt + yt*(a*tt + c*ht + a*a*borrowed.yukawa_four(y)), db + yb*a*tb, da + ya*a*ta,
            dl + a*tl + c*hl + a*a*borrowed.quartic_four(y)]


def run_sm(y, mu0, mu1, dense=False):
    """the couplings y carried from mu0 to mu1; dense: the solution as a function of ln mu^2."""
    s = solve_ivp(sm_rhs, (2*log(mu0), 2*log(mu1)), y, rtol=1e-8, atol=1e-11, dense_output=dense,
                  method='DOP853')
    return s if dense else s.y[:, -1]


def inverse_alphas(y):
    """1/alpha, 1/alpha_s, and sin^2 theta_W from the running couplings."""
    aY, a2 = 0.6*y[0]/(4*pi), y[1]/(4*pi)
    return 1/aY + 1/a2, 4*pi/y[2], (1/a2)/(1/aY + 1/a2)


def higgs_gamma(y):
    """d ln v/d ln mu = - this, for the MS-bar vev in Landau gauge: one loop here, the others borrowed."""
    g1, g2, g3, yt, yb, ya, l = y
    two, three = borrowed.higgs_field_23(y)
    return K1*(3*yt + 3*yb + ya - 9/4*g2 - 9/20*g1) + K1**2*two + K1**3*three


# --- the electroweak couplings: from alpha(0) up to M_Z, and the weak angle at the bit scale
RESPONSE = 3/(16*log(2))  # the response of a closed qubit, 1/(2 lambda) with (3/4) lambda = 2 ln 2 (eq:weak)
OPENED_CLOUD = 2/(8*pi**2)  # the next order, by the weak charge of an opened qubit: C_A g2^2/(8 pi^2)


def tick_angle(inv_alpha, g2sq, cloud=1.0):
    """sin^2 theta_W at the bit scale: 1/2 - (3 e^2/16 ln 2)(1 - next order) (eq:weak, tab:dressing)."""
    return 0.5 - WEAK_RESPONSE*4*pi/inv_alpha*RESPONSE*(1 - OPENED_CLOUD*g2sq*cloud)


def leptons_run(MZ, leptons):
    """the leptons' share of the running to M_Z, on shell: one and two loops; the third, 1e-6, is borrowed."""
    one = ALPHA/(3*pi)*sum(2*log(MZ/m) - 5/3 for m in leptons)
    two = (ALPHA/pi)**2*sum(Z3 - 5/24 + 0.5*log(MZ/m) for m in leptons)
    return one + two + given.leptons_three


def adler_heavy(x):
    """the one-loop Adler function of a quark of mass m at Q, x = m^2/Q^2, over its massless value."""
    r = sqrt(1 + 4*x)
    return 1 - 6*x + 12*x*x/r*log((r + 1)/(r - 1))


def charm_at(m, Q, a):
    """the charm quark's polarization at Q for a running mass m(Q), over alpha/3 pi, up to a constant: one loop
    and the first order of QCD, with a = alpha_s(Q)/pi. The first order goes by Schwinger's interpolation of the
    rate of e+ e- to quarks between the threshold and high energy."""
    x, w = np.polynomial.legendre.leggauss(80)
    below = 2.5*(x[:, None] - 1)  # ln of the scale over Q, from -5: what is left out there cancels
    ratio = (m/Q)**2*np.exp(-2*below)  # m^2 over the scale squared
    end = np.sqrt(np.log(1e7/(4*ratio) + 1e3))
    z = end*(x + 1)/2
    s = 4*ratio*np.exp(z*z)  # the energy squared, from the threshold up
    v = np.sqrt(-np.expm1(-z*z))  # the quarks' speed
    weight = s/(s + 1)**2*z*end*w*v*(3 - v*v)/2
    schwinger = 4/3*pi*(pi/(2*v) - (3 + v)/4*(pi/2 - 3/(4*pi)))

    def one_loop(x):
        r = np.sqrt(1 + 4*x)
        return 1 - 6*x + 12*x*x/r*np.log((r + 1)/(r - 1))
    # from the pole's mass to the running mass at Q
    h = 1e-4
    slope = (one_loop(ratio*exp(h)) - one_loop(ratio*exp(-h)))/h  # by ln m, half of ln(ratio)
    first = np.sum(weight*schwinger, axis=1) + (slope*(4/3 + log((Q/m)**2)))[:, 0]
    return 2*3*4/9*2.5*float(np.sum(w*(one_loop(ratio)[:, 0] + a*first)))


def adler_integral(q, Qlo, Qhi):
    """Delta alpha(-Qhi^2) - Delta alpha(-Qlo^2) over alpha/3pi, in QCD with running heavy masses: one loop
    here, the others borrowed."""

    def D(lnQ):
        Q = exp(lnQ)
        nf = 5 if Q >= q.mb else 4
        a = q.a(Q)
        c = borrowed.adler_234(nf)
        K = 1 + 3/4*CF*a + c[0]*a**2 + c[1]*a**3 + c[2]*a**4
        if nf == 4:
            mc, mb = q.mc*run_qcd(q.a4c, q.mc, Q, 4)[1], q.mb
        else:
            mc = q.mc*run_qcd(q.a4c, q.mc, q.mb, 4)[1]/step_m(q.a5b, 4)*run_qcd(q.a5b, q.mb, Q, 5)[1]
            mb = q.mb*run_qcd(q.a5b, q.mb, Q, 5)[1]
        return 3*(6/9 + 4/9*adler_heavy((mc/Q)**2) + 1/9*adler_heavy((mb/Q)**2))*K
    x, w = np.polynomial.legendre.leggauss(14)
    total = 0.0
    for lo, hi in ((log(Qlo), log(q.mb)), (log(q.mb), log(Qhi))):
        total += 0.5*(hi - lo)*sum(wi*D(0.5*(hi + lo) + 0.5*(hi - lo)*xi) for xi, wi in zip(x, w))
    return 2*total

_REFERENCE = {}


def reference_running(MZ, Q0):
    """the borrowed running from Q0 to M_Z, computed at its own inputs, so that only the step to our inputs enters."""
    if not _REFERENCE:
        at = borrowed.HVP_POINT

        def charm_at_Q0(x):
            q = QCD(x*MZ, at['mb']*MZ, 2*MZ, MZ, alpha_s=at['alpha_s'])
            return q.mc*run_qcd(q.a4c, q.mc, Q0, 4)[1]
        x = brentq(lambda x: charm_at_Q0(x) - at['mc']*Q0, 0.0100, 0.0190, xtol=1e-9)
        _REFERENCE['value'] = adler_integral(QCD(x*MZ, at['mb']*MZ, 2*MZ, MZ, alpha_s=at['alpha_s']), Q0, MZ)
    return _REFERENCE['value']


def forget_reference():
    """has reference_running computed anew, after a borrowed number has been changed."""
    _REFERENCE.clear()


def hadrons_run(q, MZ, step=0.0, bend=0.0):
    """Delta alpha_had^(5)(M_Z^2): the polarization of lattice QCD at Q0, carried to our scale and, by step and bend,
    to our light quarks, plus perturbative QCD above Q0 at our inputs."""
    Q0 = borrowed.HVP_POINT['split']*MZ
    shift = ALPHA/(3*pi)*(adler_integral(q, Q0, MZ) - reference_running(MZ, Q0))
    place = given.hvp_slope*log(Q0*given.mN_t0*(1 + bend)/PROTON/given.hvp_Q0) + step
    ours, theirs = q.mc*run_qcd(q.a4c, q.mc, Q0, 4)[1], borrowed.HVP_POINT['mc']*Q0
    charm = ALPHA/(3*pi)*(charm_at(ours, Q0, q.a(Q0)) - charm_at(theirs, Q0, q.a(Q0)))
    return given.hvp + given.hvp_mean + place + charm + given.hvp_high + shift + given.hvp_timelike


def alpha_msbar(dlep, dhad, MZ, MW, a5):
    """1/alpha-hat(M_Z) with the W and without the top: one loop from the charges, its QCD terms borrowed."""
    charges = 3 + 3*(2*4/9 + 3*1/9)  # sum of Q^2 over three leptons and five quarks
    d = dlep + dhad + ALPHA/pi*(5/9*charges - 1/6 - 7/4*log(MZ**2/MW**2) + borrowed.alpha_qcd(a5))
    return (1 - d)/ALPHA


# The borrowed fits of the Standard Model are in a unit in which v is 246.2196. This unit, G in the code, is set by
# our own v, so only ratios to v enter.
V_FIT = borrowed.V_PUBLISHED


def top_threshold(inv_a5, s2, Mt, MZ, a5):
    """from the couplings without the top to those with it, at M_Z, one loop with its QCD term."""
    d = (1 + a5)*log(Mt/MZ) - 15/8*a5
    s2_full = s2*(1 + (1/s2 - 8/3)/3*d/(pi*inv_a5))
    return inv_a5 + 8/(9*pi)*d, s2_full
