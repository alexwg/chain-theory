"""top_runs: solutions with one thing changed, for the numbers on the top and the Higgs boson."""
from math import exp, log, pi, sqrt

import numpy as np
from scipy.optimize import brentq, fsolve

from ours import chain, GEV, GIVEN, MA, MEV, pub


Q = {}
b = chain.Point()
G = b.G
g = lambda q: dict(Mt=q.Mt*GEV, MH=q.Mh*GEV, v=q.v*GEV, MZ=q.MZ*GEV, MW=q.MW*GEV, mb=q.mb*GEV, mc=q.mc*GEV,
                   mtmt=q.mt*GEV, als=q.alpha_s, ms=q.quark_mass('s', pub.TWO_GEV/q.flow())*MEV,
                   D21=q.nu['D21']*(MEV*1e6)**2*1e5, D31=q.nu['D31']*(MEV*1e6)**2*1e3)
P_ = lambda **k: chain.Point(near=b, **k)


def other_inputs():
    """the solution with one input moved"""
    Q['own'] = g(b)
    Q['mb'] = g(P_(mb=4.186/GEV))
    Q['mb+'] = g(P_(mb=4.196/GEV))
    q1 = P_(top=(b.Mt*GEV + 1)/GEV)
    Q['top+1'] = g(q1)
    Q['quark'] = g(P_(shift=dict(quark=1e-3)))
    Q['hadrons'] = g(P_(shift=dict(hadrons=1e-4)))
    s = 1e-3*(125.086 - Q['own']['MH'])/(Q['quark']['MH'] - Q['own']['MH'])
    Q['MH held'] = g(P_(shift=dict(quark=s)))
    Q['s_held'] = s
    Q['shift v'] = g(P_(shift=dict(v=1e-3)))
    h = 0.027576 - b.dhad
    q = g(P_(shift=dict(hadrons=h)))
    s = 1e-3*(125.086 - q['MH'])/(Q['quark']['MH'] - Q['own']['MH'])
    Q['MH held, e+e-'] = g(P_(shift=dict(hadrons=h, quark=s)))


def on_the_line():
    """lambda at the bit scale from measured masses and couplings"""
    # lambda at the bit scale from the pole masses and alpha_s, everything else measured
    MZ, inv5, s2 = 91.1880, 127.930, 0.23118
    def run(als, Mt, Mh, yt=None, lam=None):
        q = chain.QCD(1.273/GEV, 4.186/GEV, 0.9374*Mt/GEV, MZ/GEV, alpha_s=als)
        inv6, s2f = chain.top_threshold(inv5, s2, Mt, MZ, als/pi)
        s2f += GIVEN.angle_two
        g3 = sqrt(4*pi*pi*chain.run_qcd(q.a6t, 0.9374*Mt, Mt, 6)[0])
        y, l = chain.yukawa_and_quartic(Mt, Mh, als)
        return b.started(inv6, s2f, g3, yt or y, l if lam is None else lam, Mt, MZ, 2.75)
    L = lambda als, Mt, Mh, M=MA: chain.run_sm(run(als, Mt, Mh), Mt, M)[6]
    top = lambda als, Mh: brentq(lambda m: L(als, m, Mh), 165, 178, xtol=1e-4)
    Q['top at .1185, 125.09'] = top(0.11851, 125.086)
    Q['top at .1180, 125.20'] = top(0.1180, 125.20)
    Q['top at .11913'] = top(0.1191263, 125.086)
    Q['dMH_dMt'] = brentq(lambda h: L(0.11851, 172.5, h), 115, 140) - brentq(lambda h: L(0.11851, 171.5, h), 115,
            140)
    Q['MH at 172.60'] = {a: brentq(lambda h: L(float(a), 172.594, h), 115, 140) for a in ('.11851', '.1191')}
    Q['lambda, measured, 172.36'] = L(0.11851, 172.36, 125.086)
    Q['lambda, measured, 172.60'] = L(0.11851, 172.594, 125.086)
    Q['dlam_dMt'] = L(0.11851, 173.36, 125.086) - L(0.11851, 172.36, 125.086)
    Q['zero'] = {str(m): exp(brentq(lambda l: L(0.11851, m, 125.086, exp(l)), log(1e8), log(1e14)))
                 for m in (172.36, 172.594)}
    Q['MH at lambda 1/4'] = brentq(lambda h: L(0.11851, 171.5, h) - 0.25, 120, 190)
    s0 = brentq(lambda h: L(0.11851, 171.5, h), 115, 140)
    Q['dMH_dlam'] = (brentq(lambda h: L(0.11851, 171.5, h) + 3e-4, 115, 140) - s0)/-3e-4
    beta = lambda y: 2*chain.sm_rhs(0, y)[6]
    # lambda = beta = 0 at a scale of their own, m_H held; and at M_a
    def two(x):
        y = chain.run_sm(run(0.11851, x[0], 125.086), x[0], exp(x[1]))
        return [y[6]*1e3, beta(y)*1e4]
    x = fsolve(two, [171.0, 41.0])
    Q['both zero'] = [x[0], exp(x[1])]
    def two(x):
        y = chain.run_sm(run(0.11851, x[0], x[1]), x[0], MA)
        return [y[6]*1e3, beta(y)*1e4]
    x = fsolve(two, [174.0, 131.0])
    Q['both zero at M_a'] = list(x)
    d = chain.run_sm(run(0.11851, Q['top at .1185, 125.09'], 125.086), Q['top at .1185, 125.09'], MA, dense=True)
    t = np.linspace(log(1e15), log(MA), 4000)
    lam = np.array([d.sol(2*z)[6] for z in t])
    i = lam.argmin()
    Q['dip'] = [float(lam[i]), exp(t[i]), exp(t[np.argmax(lam < 0)]), float(max(abs(lam[t > log(1e16)])))]
    f = lambda m: (lambda s: min(s.sol(2*z)[6] for z in np.linspace(log(1e16), log(MA),
            800)))(chain.run_sm(run(0.11851, m, 125.086), m, MA, dense=True))
    Q['30 MeV'] = Q['top at .1185, 125.09'] - brentq(f, 170.5, 171.6, xtol=1e-4)


def other_conditions():
    """other conditions for the top's coupling at the bit scale, with our own gauge couplings"""
    # other conditions for the top's coupling at the bit scale, with lambda = 0 there, our own point's gauge couplings
    e = b.at_Ma[3]
    Mt = b.Mt/G
    Ma = b.Ma/G
    e2 = 4*pi/b.at_Ma[0]
    Q['yt2 over e2'] = e[3]/e2
    # pole masses from y_t^2 and lambda at M_a
    def low(yt2, lam=0.0, yb2=None):
        y = e.copy()
        y[3] = yt2
        y[6] = lam
        T = Mt
        if yb2:
            y[4] = yb2
        for _ in range(12):
            z = chain.run_sm(y, Ma, T)
            als = b.alpha_s
            new = chain.pub.REF_TOP + (sqrt(z[3]) - 0.93480082 + 0.0004415*(als - 0.1181)/0.0007)/0.00556
            if abs(new - T) < 1e-4:
                break
            T = new
        s = chain.run_sm(y, Ma, T)
        mh = brentq(lambda h: chain.yukawa_and_quartic(T, h, b.alpha_s)[1] - s[6], 60, 260)
        return T, mh, s
    T0, H0, s0 = low(e[3])
    Q['back'] = [T0, H0]
    Q['yt2 = e2'] = low(e2)[:2]
    Q['yt2 = e2, dressed'] = low(e2/2/b.at_Ma[2])[:2]
    T1 = low(e[3]*1.02)[0]
    Q['pc'] = (T1/T0 - 1)*100
    s = lambda y: sqrt(y[3]/y[4])
    Q['ratio at m_t, at M_a'] = [59.4, 59.4*s(e)/s(s0)]
    z = low(e[3], 0.0, e[3]/59.41**2)[2]
    Q['m_b factor'] = sqrt(z[4]/s0[4])
    # one loop with V = l|H|^4: no quadratic term, 6 l + q2 - 6 y_t^2 = 0; no running of the mass term, 12 l + 6
    # y_t^2 - m2 = 0; l = 0 in both
    q2 = 9/4*e[1] + 3/4*0.6*e[0]
    m2 = 9/2*e[1] + 3/2*0.6*e[0]
    Q['MH, no quadratic term'] = low(q2/6)[1]
    Q['MH, mass term stands'] = low(m2/6)[1]
    Q['MH, lambda 1/4'] = low(e[3], 0.25)[1]
    Q['MH, lambda -1.99e-4'] = low(e[3], -1.99e-4)[1] - H0
    Q['MH, -2.1e-4, -3.9e-4'] = [low(e[3], x)[1] - H0 for x in (-2.1e-4, -3.9e-4)]


def of_the_vev():
    """the count over the weight of an insertion at the measured masses, and at other cutoffs"""
    # the count over the weight of an insertion at the measured masses, and at other cutoffs
    from scipy.integrate import quad
    def weight(cut, Mt=172.594, Mh=125.086, MW=80.3626, als=0.11851):
        MZ = 91.1880
        q = chain.QCD(1.273/GEV, 4.186/GEV, 0.9374*Mt/GEV, MZ/GEV, alpha_s=als)
        inv6, s2f = chain.top_threshold(127.930, 0.23118, Mt, MZ, als/pi)
        s2f += GIVEN.angle_two
        g3 = sqrt(4*pi*pi*chain.run_qcd(q.a6t, 0.9374*Mt, Mt, 6)[0])
        yt, l = chain.yukawa_and_quartic(Mt, Mh, als)
        y = b.started(inv6, s2f, g3, yt, l, Mt, MZ, 2.75)
        T = pub.REF_TOP
        s = chain.run_sm(chain.run_sm(y, Mt, T), T, 60.0, dense=True)
        u = min(cut, T)
        run = quad(lambda t: chain.higgs_gamma(s.sol(2*t)), log(u), log(T))[0]
        H = s.sol(2*log(u))
        g2, gY = H[1], 0.6*H[0]
        gz = g2 + gY
        s2 = gY/gz
        gL, gR = -0.5 + s2, s2
        LV = chain.landau_vev(Mt, Mh, MW, als)
        MZ2 = gz*(LV*exp(run)*chain.V_FIT)**2/4
        dW, dZ = g2/2*0.75*chain.K1, gz*chain.K1*((gL**2 + gR**2)*0.75 + gL*gR*(1 - 3*log(MZ2/u**2)))
        return LV*exp(run)*(1 + dW + dZ + GIVEN.cloud_two), LV*exp(run), dW, dZ
    V, v0 = chain.V_COUNT*GEV, 246.21965
    w = weight(125.086)
    Q['V(m_H)'], Q['Landau'], Q['dW'], Q['dZ'], Q['count over V'] = w[0]*v0, w[1]*v0, 100*w[2], 100*w[3], V/w[0]/v0
    Q['cutoff'] = brentq(lambda k: weight(k)[0]*v0 - V, 123, 131)
    Q['top for v'] = brentq(lambda m: weight(125.086, m)[0]*v0 - V, 170, 173)
    Q['at'] = {n: (w[0]/weight(m)[0] - 1)*100 for n, m in (('W', 80.36), ('Z', 91.19), ('top', 171.5))}


def asked_by_higgs():
    """lambda at the bit scale that the measured Higgs boson asks for"""
    # lambda_H(M_a) that the measured m_H asks for with the top of the quark chain
    MZ, inv5, s2 = 91.1880, 127.930, 0.23118
    def L(als, Mt, Mh):
        q = chain.QCD(1.273/GEV, 4.186/GEV, 0.9374*Mt/GEV, MZ/GEV, alpha_s=als)
        inv6, s2f = chain.top_threshold(inv5, s2, Mt, MZ, als/pi)
        s2f += GIVEN.angle_two
        g3 = sqrt(4*pi*pi*chain.run_qcd(q.a6t, 0.9374*Mt, Mt, 6)[0])
        y, l = chain.yukawa_and_quartic(Mt, Mh, als)
        return chain.run_sm(b.started(inv6, s2f, g3, y, l, Mt, MZ, 2.75), Mt, MA)[6]
    e = b.at_Ma[3]
    Q['lambda, QCD alone'] = L(0.1189, 171.52, 125.086)
    Q['lambda, the chain'] = L(b.alpha_s, 171.176, 125.086)
    Q['by the slope'] = [(125.086 - 125.45)/Q['dMH_dlam'], (125.086 - 124.475)/Q['dMH_dlam']]


other_inputs()
on_the_line()
other_conditions()
of_the_vev()
asked_by_higgs()
