"""rules: the paper's formulas with free entries, for the alternatives that it names: the ways of a network, the
records of alpha(0), and the neutrinos' matrix. Also our own values.
"""
import math
import sys
from math import degrees, exp, pi, sqrt

import numpy as np

from ours import ALPHA, C, chain


sys.dont_write_bytecode = True
AINV = 1/ALPHA
P = chain.Point()
O = {k: float(v) for k, v in C.center_of(P).items() if k != '_nu'}
# m_e in GeV
ME = 0.51099895069e-3
# the bit scale in GeV
MA = P.Ma*ME
# MeV
LAM3 = P.lam3*ME*1e3
# the bits of the final horizon
NT = (67*exp(AINV))**2
MU_E, TAU_E = O['mu'], P.m_tau
MEAS = dict(ainv=(137.035999177, 2.1e-8), mu=(206.7682827, 4.6e-6), mp=(1836.152673426, 3.2e-8),
            tau=(1776.93, 0.09), v=(246.21965, 6e-5))


# (the ways of the electron's network, those that the hub of the next generation adds), by a rule w(d1, d2) for one
# link
def ways(w):
    e = 3*w(3, 3) + w(3, 4) + 3*w(4, 2) + w(2, 2)
    return e, w(3, 4) + 3*w(4, 2) + w(2, 2)


def mass_ratio(sm, se, whole=True):
    """m_mu/m_e of two first powers; whole: with the photon cloud of the muon."""
    return (sm/se)**2*(MU_E/(963/67)**2 if whole else 1)


def alpha_inv(weights, N=31104):
    return N/sum(n*sqrt(k) for k, n in weights.items())


def neutrinos(L=None, k=None, eta=2*pi/3, u=(0, 1, 1), v=(1, 1, 3), w=(1, 1, 0), closed=1/8, extra=None):
    L = LMEV if L is None else L
    k = P.kappa if k is None else k
    u, v, w = (np.array(x, float) for x in (u, v, w))
    m = np.outer(u, u) + k*(np.exp(1j*eta)*np.outer(v, v) + closed*np.outer(w, w))
    m = m if extra is None else m + extra
    return look(m, L)


def look(m, L):
    e, U = np.linalg.eigh(m.conj().T@m)
    e = np.sqrt(abs(e))
    s13 = abs(U[0, 2])**2
    s12, s23 = abs(U[0, 1])**2/(1 - s13), abs(U[1, 2])**2/(1 - s13)
    J = (U[0, 0]*U[1, 1]*np.conj(U[0, 1])*np.conj(U[1, 0])).imag
    r = sqrt(max(s12*(1 - s12)*s23*(1 - s23)*s13, 1e-300))
    M = L*e
    d = degrees(math.atan2(J/(r*(1 - s13)), (abs(U[1, 0])**2 - s12*(1 - s23) - (1 - s12)*s23*s13)/(2*r)))%360
    return dict(m=M, s12=s12, s13=s13, s23=s23, delta=d, D21=(M[1]**2 - M[0]**2)*0.1,
                D31=(M[2]**2 - M[0]**2)*1e-3, total=sum(M), bb=abs(m[0, 0])*L,
                ratio=(e[1]**2 - e[0]**2)/(e[2]**2 - e[0]**2), beta=sqrt(sum(abs(U[0])**2*M**2)))


# the neutrinos' scale in m_e
LNU = float(P.nu['m'][2]/look(np.outer((0, 1, 1), (0, 1, 1)) + P.kappa*(np.exp(2j*pi/3)*np.outer((1, 1, 3),
        (1, 1, 3)) + np.outer((1, 1, 0), (1, 1, 0))/8), 1.0)['m'][2])
# in meV
LMEV = LNU*ME*1e12
