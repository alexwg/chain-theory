"""neutrinos: their masses, mixing, and phases (the paper's Sec. Neutrinos; eq:csd3, eq:nuscale)."""
import math
from math import exp, log, pi, sqrt

import numpy as np
from scipy.integrate import quad

from . import borrowed
from .counts import LEPTON
from .inputs import QUTRIT, PHASE_SENSE
from .masses import landau_vev
from .running import K1, V_FIT, run_sm


RING = (1 - 1/QUTRIT**2)/QUTRIT**2  # 8/81: the ring is open with the chance 8/9, and the electron's share is 1/9
CLOSED_RING = 1/8  # the weight of the closed ring against the open one


def mass_matrix(scale, kappa):
    """m = scale [u u^T + kappa (e^{i eta} v v^T + w w^T/8)], eta = 2 pi/3 (eq:csd3)."""
    u, v, w = np.array([0, 1, 1.]), np.array([1, 1, 3.]), np.array([1, 1, 0.])
    eta = 2*pi/3*PHASE_SENSE
    return scale*(np.outer(u, u) + kappa*(np.exp(1j*eta)*np.outer(v, v) + CLOSED_RING*np.outer(w, w)))


def with_masses(K, masses):
    """the same matrix with other masses: K = U* m U^dagger, with the same U."""
    _, U = np.linalg.eigh(K.conj().T@K)
    m = np.diag(U.T@K@U)
    return U.conj()@np.diag(m*np.array(masses)/abs(m))@U.conj().T


def neutrino_mixing(scale, kappa):
    """the masses (the singular values: U^T m U = diag), the angles, and the phases in degrees, of the mass matrix."""
    m = mass_matrix(1.0, kappa)
    e, U = np.linalg.eigh(m.conj().T@m)
    e = np.sqrt(abs(e))
    U = U*np.exp(-0.5j*np.angle(np.diag(U.T@m@U)))
    s13 = abs(U[0, 2])**2
    s12, s23 = abs(U[0, 1])**2/(1 - s13), abs(U[1, 2])**2/(1 - s13)
    J = (U[0, 0]*U[1, 1]*np.conj(U[0, 1])*np.conj(U[1, 0])).imag
    r = sqrt(s12*(1 - s12)*s23*(1 - s23)*s13)
    cosine = (abs(U[1, 0])**2 - s12*(1 - s23) - (1 - s12)*s23*s13)/(2*r)
    delta = math.degrees(math.atan2(J/(r*(1 - s13)), cosine)) % 360
    a21, a31 = (2*math.degrees(np.angle(U[0, i]*np.conj(U[0, 0]))) % 360 for i in (1, 2))
    M = scale*e
    return dict(m=M, s12=s12, s13=s13, s23=s23, delta=delta, a21=a21, a31=(a31 + 2*delta) % 360,
                D21=M[1]**2 - M[0]**2, D31=M[2]**2 - M[0]**2, total=sum(M), beta=sqrt(sum(abs(U[0])**2*M**2)),
                bb=abs(m[0, 0])*scale, ratio=(e[1]**2 - e[0]**2)/(e[2]**2 - e[0]**2))


def operator_slope(y):
    """d ln(the neutrinos' operator)/d ln mu at the couplings y: one loop here, the others borrowed."""
    g2, l = y[1], y[6]
    T = 3*y[3] + 3*y[4] + y[5]
    two, three = borrowed.weinberg_23(y)
    return K1*(4*l - 3*g2 + 2*T) + K1**2*two + K1**3*three


def operator_running(couplings_at_ref, top, Ma):
    """the factor by which the running from the bit scale to the scale of the borrowed vev changes the neutrinos'
    operator. Masses are in the unit of the fits."""
    s = run_sm(couplings_at_ref, top, Ma, dense=True)
    return exp(-quad(lambda t: operator_slope(s.sol(2*t)), log(top), log(Ma), limit=200, epsrel=1e-8)[0])


def operator_matching(couplings, vev, top):
    """the operator's matching to a mass at one loop (Chankowski and Wasowicz 2002)."""
    g2, gY, l = couplings[1], 0.6*couplings[0], couplings[6]
    gz = g2 + gY
    v2 = (vev*V_FIT)**2
    MZ2, Mh2 = gz*v2/4, 2*l*v2
    x = lambda m2: log(m2/top**2) - 1
    return 1 + 2*K1*(g2/4*1.5 + gz/8*1.5 + gz/2*(x(MZ2) + 0.5 - x(MZ2)/4) + Mh2*x(Mh2)/(2*v2))


def solve(s):
    """Lambda_nu = 67^2 2 sin^2 theta_W(M_a) v^2 r/M_a (eq:nuscale), kappa, and what follows from them, at a solution
    s. The weak dressing enters kappa as it enters the weak coupling."""
    top, sin2_bit = borrowed.REF_TOP, s.at_Ma[2]
    vev = landau_vev(s.Mt/s.G, s.Mh/s.G, s.MW/s.G, s.alpha_s)  # over v
    y = run_sm(s.y, s.Mt/s.G, top)
    run, match = operator_running(y, top, s.Ma/s.G), operator_matching(y, vev, top)
    scale = LEPTON[0]**2*2*sin2_bit*(vev*s.v)**2/s.Ma*run*match*(1 + s.shifted('nu'))
    kappa = RING/sqrt(2*sin2_bit)*(1 + s.shifted('kappa'))
    return dict(scale=scale, kappa=kappa, vev=vev*s.v, running=run, matching=match,
                **neutrino_mixing(scale, kappa))
