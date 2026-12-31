"""skies: skies other than ours, for what the paper says of other assumptions: the program's own sky with one
thing changed, its acoustic angle, DESI's thirteen distances, and what one change fitted to them gains. By
the measurements' errors alone.
"""
import copy
from math import exp, log, sin, sinh, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize_scalar

from ours import DESI, World


w = World()
c, C = w.chain, w.C
BAO = list(DESI.values())
ZS = [float(z) for z in DESI]
T = w.T
ETH = C.DATA['theta'][3]
TH0 = C.DATA['theta'][2]
V = np.zeros((13, 13))
m = []
for b in BAO:
    i = len(m)
    m += [b[0]] if len(b) == 2 else [b[0], b[2]]
    V[i, i] = b[1]**2
    if len(b) > 2:
        V[i + 1, i + 1] = b[3]**2
        V[i, i + 1] = V[i + 1, i] = b[4]*b[1]*b[3]
m = np.array(m)
VI = np.linalg.inv(V)
LT = log(T/c.FIT_T)


def sky(oL=1.0, oc=1.0, ob=1.0, nu=None):
    s = copy.copy(w.sky)
    s.oL, s.oc, s.ob = w.sky.oL*oL, w.sky.oc*oc, w.sky.ob*ob
    s.nu = list(nu) if nu is not None else list(w.sky.nu)
    s.setup()
    return s


def E2(s, z, late=0.0, w0=-1.0, ok=0.0, wa=0.0):
    """H^2 over the fit's 100, with matter that comes after last scattering, a w, or a curvature omega_k =
    Omega_k h^2"""
    lz = log(1 + z)
    return s.oL*exp(3*(1 + w0 + wa)*lz - 3*wa*z/(1 + z)) + (s.b + s.oc + late)*exp(3*lz) + (c.FIT_GAMMA
            + s.n(lz))*exp(4*lz) + ok*exp(2*lz)


def dm(s, z, **k):
    x = quad(lambda l: exp(l)/sqrt(E2(s, exp(l) - 1, **k)), LT, log(1 + z), epsrel=1e-8, limit=300)[0]
    o = k.get('ok', 0.0)
    return x if not o else sinh(sqrt(o)*x)/sqrt(o) if o > 0 else sin(sqrt(-o)*x)/sqrt(-o)


def theta(s, early=0.0, **k):
    """100 theta_MC; early: last scattering at 1 + z larger by this share"""
    z = (1 + c.pub.last_scattering(s.b, s.b + s.oc + s.n(0.0))[0])*(1 + early) - 1
    load = lambda l: exp(l)/s.E(l)/sqrt(3*(1 + c.pub.THETA_LOAD*s.b*exp(-l)))
    return 100*quad(load, log(1 + z), log(1e8), limit=400, epsrel=1e-9)[0]/dm(s, z, **k)


def ruler(s, early=0.0):
    return s.sound((1 + s.z_drag)*(1 + early) - 1)*s.scale[1]


def distances(s, rd=1.0, early=0.0, **k):
    r = ruler(s, early)*rd
    o = []
    for i, z in enumerate(ZS):
        D, H = dm(s, z, **k)/r, 1/sqrt(E2(s, z, **k))/r
        o += [(z*D*D*H)**(1/3)] if i == 0 else [D, H]
    return np.array(o)


def desi(s, **k):
    d = distances(s, **k) - m
    return float(d@VI@d)


def H0(s, **k):
    return 100*sqrt(E2(s, 0.0, **k))


def Om(s, late=0.0, **k):
    return (s.b + s.oc + late + s.n(0.0))/E2(s, 0.0, late=late, **k)


SN, ESN = 0.310, 0.012


def fit1(f, lo, hi):
    """the best x, its error, and the chi-squared there"""
    r = minimize_scalar(f, bounds=(lo, hi), method='bounded', options=dict(xatol=1e-5*(hi - lo)))
    h = (hi - lo)*1e-2
    k = (f(r.x + h) - 2*r.fun + f(r.x - h))/h**2
    return r.x, sqrt(2/k), r.fun
