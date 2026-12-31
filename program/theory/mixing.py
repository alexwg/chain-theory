"""mixing: the quarks' mass matrices from the counts, the ratios of their masses, and their mixing (the paper's Sec.
Quarks; eq:texture), and what the mixing does to the B mesons and the kaons (tab:processes)."""
import math
from math import log, pi, sqrt

import numpy as np
from scipy.optimize import fsolve

from . import borrowed
from .borrowed import given
from .counts import KEPT, KEPT_OF, QUARK, WHOLE_ARM, color_ways, plane_chance
from .inputs import PHASE_SENSE, QUQUART, QUTRIT
from .running import V_FIT, pole_over_msbar

# the weight g of a way in a step between two generations against one in a mass (tab:factors): a step leaves 36^3 -
# 4^3 directions open at each side, and a mass 36^3 - 4^2
STEP_WEIGHT = ((WHOLE_ARM**3 - QUQUART**2)/(WHOLE_ARM**3 - QUQUART**3))**2


def texture(first=0.0):
    """M_u and M_d in units of 1125^2 (eq:texture), with the factors of tab:factors. first: the number t of colors
    that stay open in the down quark."""
    s = np.array(QUARK)/QUARK[1]  # s, the ways that a measurement leaves open
    plane = plane_chance(2, QUTRIT)  # 4/9: two measurements each find a plane of the three directions
    label = 1/sqrt(plane)  # f, the direction of a hub in the first step: a chance enters an amplitude by its root
    c = (1/plane)**np.array([2, 2, 3])  # c, the 2, 2, and 3 color links that the unit of charge crosses
    kept = KEPT/KEPT_OF  # rho, the outcomes that stay as this unit leaves
    exchange = 1/sqrt(color_ways(2))  # the overlap of the two pairings of four ends
    ways_d = [color_ways(2), color_ways(1), color_ways(0)]  # w, the ways in which the measurements enter a qutrit
    ways_u = [color_ways(0), color_ways(1), color_ways(0)]  # up members: at a step, sqrt(1 x 3) is the size of o
    open_d, open_u = [first, 1, 3], [1, 1, 3]  # t, the colors that stay open
    # the phase of o, from the two orders of a swap and a measurement (input 3c), one way round as on the neutrinos'
    # rings (lem:s-one-way-all)
    phase = (PHASE_SENSE*pi/2, PHASE_SENSE*pi/6)
    Md, Mu = np.zeros((3, 3), complex), np.zeros((3, 3), complex)
    for i in range(3):
        Md[i, i] = open_d[i]*s[i]**2
        Mu[i, i] = kept*open_u[i]*(c[i]*s[i])**2
    # f at the two steps: the direction of a hub, and at the top the 8 of 9 states of a string that are not the
    # singlet
    for i, (fd, fu) in enumerate(((label, label), (1.0, 1 - 1/QUTRIT**2))):
        Md[i, i+1] = Md[i+1, i] = s[i]*s[i+1]*sqrt(ways_d[i]*ways_d[i+1])*exchange*fd*STEP_WEIGHT
        Mu[i, i+1] = (kept*c[i]*c[i+1]*s[i]*s[i+1]*sqrt(ways_u[i]*ways_u[i+1])*exchange*fu*np.exp(1j*phase[i])*
                      STEP_WEIGHT)
        Mu[i+1, i] = np.conj(Mu[i, i+1])
    return Mu, Md


def by_size(M):
    """the eigenvalues of a matrix by size, the smallest first, and its eigenvectors."""
    e, U = np.linalg.eigh(M)
    o = np.argsort(abs(e))
    return abs(e[o]), U[:, o]


def quark_ratios(top_scale=1.0):
    """the six counts in the unit (1125/67)^2, and the mixing matrix. In the masses, the down quark has t = 0 open
    colors. In the mixing, which takes the mean, it has t = 3 - 4 = -1 (eq:mixingmatrix), and the three counts fix the
    norms of the three networks."""
    Mu, Md = texture(0.0)
    T = np.diag([1, 1, sqrt(top_scale)])
    Mu = T@Mu@T
    d, _ = by_size(Md)
    u, Uu = by_size(Mu)
    B = texture(-1.0)[1]
    f = lambda x: np.log(by_size(B*np.outer(np.exp(x), np.exp(x)))[0]/d)
    n = np.exp(fsolve(f, [-0.05, 0, 0], xtol=1e-13))
    return u, d, Uu.conj().T@by_size(B*np.outer(n, n))[1]


def triangle(V):
    """phi1, phi2, phi3 in degrees, J, and sin 2 phi1."""
    ang = lambda a, b, c, d: math.degrees(np.angle(-V[a]*np.conj(V[b])/(V[c]*np.conj(V[d]))))
    p1, p2, p3 = ang((1,0),(1,2),(2,0),(2,2)), ang((2,0),(2,2),(0,0),(0,2)), ang((0,0),(0,2),(1,0),(1,2))
    J = float((V[0,1]*V[1,2]*np.conj(V[0,2])*np.conj(V[1,1])).imag)
    return p1, p2, p3, J, math.sin(2*math.radians(p1))


# --- what the mixing does: the B mesons and the kaons. s is a solution (solution.py), all in units of m_e.
def meson_masses(s):
    """the masses of the B and the B_s: the line of lattice QCD in the bottom quark's mass, taken at our own mass."""
    unit = s.flow()
    step = borrowed.MB_SLOPE*(s.mb*unit - borrowed.MB_POINT)
    return dict(Bd=(given.Bd_line*borrowed.MB_POINT + step)/unit,
                Bs=(given.Bs_line*borrowed.MB_POINT + step)/unit)


def decay_constant_steps(s, meson):
    """the change of the decay constants of the B and the B_s from the lattice's masses of the mesons to our own."""
    there = {k: borrowed.TABLE[k + '_line'].value*borrowed.MB_POINT for k in meson}
    return {k: (m*s.flow()/there[k])**borrowed.FB_POWER for k, m in meson.items()}


def box(x):
    """the W's box with two equal quarks, x = (m/M_W)^2 (Inami and Lim 1981)."""
    return x*(1 + 9/(1 - x) - 6/(1 - x)**2 - 6*x*x*log(x)/(1 - x)**3)/4


def box_charm_top(xc, xt):
    """the W's box with the charm quark and the top, for a small x_c."""
    return xc*(-log(xc) + (xt*xt - 8*xt + 4)*log(xt)/(4*(1 - xt)**2) + 3*xt/(4*(xt - 1)))


def top_over_w(s):
    """(m_t/M_W)^2 with the top's running mass in QCD alone, as the loops of the W take it."""
    return (s.Mt/pole_over_msbar(s.q.a6t)/s.MW)**2


def fermi(s):
    """G_F, from our own v."""
    return 1/(sqrt(2)*s.v**2)


def mixing_of_b(s):
    """Delta m_d and Delta m_s."""
    V, m = s.V, meson_masses(s)
    at = decay_constant_steps(s, m)
    f_bag = given.fBsB_fpi*s.carried('fBs')*s.f_pi()*(1 + s.shifted('bag'))
    loops = fermi(s)**2*s.MW**2/(6*pi**2)*box(top_over_w(s))*given.eta_B*(1 + given.ew_tt)

    def split(quark, meson, f):
        return loops*m[meson]*(f*at[meson]*abs(V[2, quark]*V[2, 2]))**2
    return split(0, 'Bd', f_bag/(given.xi_B*s.carried('xi_B'))), split(1, 'Bs', f_bag)


def b_to_muons(s):
    """the width of B_s -> mu mu, for the heavier state of the B_s."""
    V, m, at = s.V, meson_masses(s)['Bs'], decay_constant_steps(s, meson_masses(s))['Bs']
    point = borrowed.MUON_PAIR_POINT
    f = given.fBs_fpi*s.carried('fBs')*s.f_pi()*at
    loops = (given.muon_pair*(s.Mt/s.G/V_FIT/point['Mt'])**point['powers'][0]
             * (s.alpha_s/point['alpha_s'])**point['powers'][1])
    half = 2*s.muon/m
    return ((fermi(s)*s.MW)**4/pi**4*abs(V[2, 1]*V[2, 2])**2*m**3*f**2/(8*pi)*half**2*sqrt(1 - half**2)
            * loops**2*given.muon_pair_qed)


def kaons_short(s):
    """Im M_12 of the kaons over sqrt2, without its long-distance part: |epsilon_K| Delta m_K/(sqrt2 sin phi_eps)."""
    V, xt, xc = s.V, top_over_w(s), (s.mc/s.MW)**2
    lu = np.conj(V[0, 1])*V[0, 0]
    lt = np.conj(V[2, 1])*V[2, 0]*abs(lu)/lu  # V_ts* V_td, in the phase in which V_us* V_ud is real
    ratio = s.quark_mass_ratios(borrowed.TWO_GEV/s.flow())['ud']
    down = 2/(1 + ratio)*s.own[0]  # the d quark of the neutral kaon, heavier than the mean of u and d
    mK = sqrt(given.kaon_line*(down + s.own[1]))/s.flow()
    fK_fpi = given.fK_fpi*s.carried('fK')
    fK = fK_fpi*s.f_pi()*borrowed.neutral_kaon(fK_fpi, s.own[0], s.own[1], down)
    top = -lt.real*given.eta_tt*(1 + given.ew_tt)*(box(xt) + xc - 2*box_charm_top(xc, xt))
    charm = abs(lu)*given.eta_ut*(1 + given.ew_ut)*(xc - box_charm_top(xc, xt))
    return ((fermi(s)*fK*s.MW)**2/(6*sqrt(2)*pi**2)*given.B_K*s.carried('B_K')*mK*abs(lt.imag)
            * (1 + given.dim_eight)*(top - charm))


def kaons_long(s):
    """rho xi_0, the long-distance part of |epsilon_K|/sin phi_eps, from two pions: Im A_0/Re A_0 of lattice QCD at
    our own mixing."""
    V = s.V
    phase = (np.conj(V[2, 1])*V[2, 0]/(np.conj(V[0, 1])*V[0, 0])).imag
    return given.eps_long*given.xi_zero*abs(phase/borrowed.EPS_TAU)


def phi_s(V):
    """-2 beta_s, in radians."""
    return -2*abs(float(np.angle(-V[2, 1]*np.conj(V[2, 2])/(V[1, 1]*np.conj(V[1, 2])))))
