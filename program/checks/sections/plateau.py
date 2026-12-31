"""plateau: inflation by the program's own classes: the perturbations with another count of units, the
densities with other closings, the angle with another Lambda.
"""
import math

from scipy.optimize import brentq
from scipy.special import lambertw

from ours import chain, CLOSED, DENSITY, our, R


JEND = 4*math.pi*12**8
KT = R['quoted_at']['k_over_T']
# the reduced Planck mass over M_a
MPR = chain.MP_OVER_MA
AS0, NS0 = our('A_s'), our('n_s')


def roll(k=1.0, he=1.0):
    """the perturbations with k times our units at the zero and he times our H at the end"""
    r = chain.Perturbations.__new__(chain.Perturbations)
    r.He, r.T = he*CLOSED['H_end']/MPR, math.sqrt(he)*CLOSED['T_end']/MPR
    r.jend = k*JEND
    r.H0 = brentq(lambda h: r.background(h) - r.He, 0.9*r.He, 2.6*r.He, xtol=1e-15, rtol=1e-9)
    r.background(r.H0)
    return r


_base = None


def tilt(k=1.0, he=1.0):
    """10^9 A_s and n_s, on the program's own scale"""
    global _base
    if _base is None:
        _base = roll().spectrum(KT)['A']
    s = roll(k, he).spectrum(KT)
    return s['A']/_base*AS0, s['n'], s


def dens(n=12.0, w=1.0, shed=1.0, mass=1.0):
    """omega_b and Omega_c/Omega_b for n closings, the weight w for each bit times e^{-dS}, each closing leaving
    shed times our relics"""
    mX = CLOSED['relic']*mass
    dS = lambda n, w: float(-2*lambertw(-math.sqrt(n/w*math.pi/4)*mX, -1).real)
    # H over ours
    d, d0 = dS(n, w), CLOSED['relic_entropy']
    h = mX/CLOSED['relic']*d0/d
    ob = DENSITY['ob']*(n/12)*h**1.5
    rat = DENSITY['oc']/DENSITY['ob']*shed*math.exp(d0 - d)*mass
    return ob, rat, h, d


def theta(L=1.0, b=1.0, c=1.0):
    """100 theta_MC with Lambda, omega_b, omega_c times the given factors"""
    p = theta.p = getattr(theta, 'p', None) or chain.Point()
    G0 = chain.G_LAMBDA
    chain.G_LAMBDA = G0*L
    try:
        s = chain.Sky(p.Ma, p.nu['m'])
        s.ob *= b
        s.oc *= c
        s.setup()
        return 100*s.look(chain.FIT_T)['theta']
    finally:
        chain.G_LAMBDA = G0
