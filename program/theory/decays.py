"""decays: the widths of the Z, the W, the top, the Higgs boson, and the tau, and the rates and levels of positronium
(the paper's Secs. Decays and Atoms). Rates are in units of m_e, and G_F = 1/(sqrt2 v^2) from our own v."""
from math import log, pi, sqrt

from . import borrowed
from .borrowed import given
from .counts import ALPHA, PROTON
from .masses import MUON
from .running import a_from_lambda3, run_qcd


def phase_space(x):
    """the phase space of a fermion's decay to three, x the square of the heaviest product's mass over its own."""
    return 1 - 8*x + 8*x**3 - x**4 - 12*x*x*log(x)


def z_pole(s):
    """the observables of the Z pole, by the formulas of the Standard Model at our couplings (tab:weak)."""
    G = s.G
    o = borrowed.z_pole(s.Mh/G, s.Mt/G, s.alpha_s, s.dlep + s.dhad, s.MZ/G)
    angle = s.s2 + given.eff_less_msbar + s.shifted('angle')
    w = given.quark_angles

    def asymmetry(charge, less=0.0):
        g = 1 - 4*charge*(angle + less)
        return 2*g/(1 + g**2)
    Al = asymmetry(1)
    Ab, Ac, As = (asymmetry(q, w*borrowed.QUARK_ANGLES[k]) for k, q in (('b', 1/3), ('c', 2/3), ('s', 1/3)))
    return dict(angle=angle, width=o['GZ']*1e-3*G, lepton=o['Ge']*1e-3*G, inv=3*o['Gnu']*1e-3*G,
                sigma=o['had']/G**2, Rl=o['Rl']*1e-3, Rb=o['Rb']*1e-3, Rc=o['Rc']*1e-3, Al=Al, Ab=Ab, Ac=Ac,
                As=As, FBl=0.75*Al*Al, FBb=0.75*Al*Ab, FBc=0.75*Al*Ac)


def w_boson(s):
    """(width, share of one lepton) of the W."""
    quarks = given.w_quarks*borrowed.w_hadrons(run_qcd(s.q.a5b, s.q.mb, s.MW, 5)[0])
    return given.w_loops*s.MW**3/(12*pi*s.v**2)*(3 + 6*quarks), 1/(3 + 6*quarks)


def top_width(s):
    """the width of the top quark."""
    w = (s.MW/s.Mt)**2
    return s.Mt**3/(sqrt(2)*s.v**2)/(8*sqrt(2)*pi)*(1 - w)**2*(1 + 2*w)*borrowed.top_width(s.alpha_s)


def higgs_width(s):
    """(width, shares) of the Higgs boson."""
    G = s.G
    width, shares = borrowed.higgs_width(s.Mh/G, s.MW/G, s.MZ/G, s.mb/G, s.mc/G, s.m_tau/G, s.alpha_s)
    return width*1e-3*G, shares


def tau_hadrons(s):
    """R_tau: the tau's rate to hadrons over that to an electron. The rates of lattice QCD depend on m_tau over
    color's scale alone, and the slope of the perturbative series carries them to our value of this ratio."""
    if s.scale == 'lattice':
        lam, at = given.lam3_t0/given.t0_star/given.mN_t0*PROTON, borrowed.TAU_POINT/given.mN_t0*PROTON
    else:
        lam, at = s.lam3, borrowed.TAU_POINT/s.flow()
    there = run_qcd(a_from_lambda3(s.mc/lam), s.mc, at, 3)[0]
    here = run_qcd(s.q.a3c, s.mc, s.m_tau, 3)[0]
    move = 3*(borrowed.tau_series(here) - borrowed.tau_series(there))
    V = abs(s.V)
    return ((given.tau_ud*s.carried('tau_ud') + move)*V[0, 0]**2
            + (given.tau_us*s.carried('tau_us') + move)*V[0, 1]**2)


def tau_width(s):
    """the width of the tau, all channels together."""
    M = s.m_tau
    light = 1 + 1/s.photon.inv(M)/(2*pi)*(25/4 - pi**2)

    def to(m):
        return (1/(sqrt(2)*s.v**2))**2*M**5/(192*pi**3)*phase_space((m/M)**2)*(1 + 3/5*(M/s.MW)**2)*light
    electron, muon = to(1.0), to(MUON)
    return electron*(1 + muon/electron + tau_hadrons(s))


def tau_leptons(s):
    """the tau's rate to a muon over that to an electron."""
    return phase_space((MUON/s.m_tau)**2)/phase_space(1/s.m_tau**2)*(1 + 9/5*(MUON/s.MW)**2)/(1 + 9/5/s.MW**2)


def positronium_rates():
    """the rates of para- and ortho-positronium: the first orders here, the higher ones borrowed."""
    x, L = ALPHA/pi, log(1/ALPHA)
    para = ALPHA**5/2*(1 - (5 - pi**2/4)*x + borrowed.positronium_para(ALPHA, x, L))
    ortho = 2*(pi**2 - 9)/(9*pi)*ALPHA**6*(1 + borrowed.positronium_ortho(ALPHA, x, L))
    return para, ortho


def positronium_levels():
    """the intervals between the levels of positronium, and the shift of the 1S level of U91+, in units of m_e."""
    powers = dict(ps_triplet=4, ps_1s_2s=2, ps_2s_2p0=4, ps_2s_2p1=4, ps_2s_2p2=4, ps_2s_1p1=4, uranium_shift=2)
    return {k: getattr(given, k)*ALPHA**n for k, n in powers.items()}


def hadron_rate(s, energies, flavors, weights=None):
    """R, the rate of e+ e- to hadrons over that to muon pairs, in the mean over some energies."""
    weights = weights or [1]*len(energies)
    ways = 3*sum(q*q for q in (2/3, -1/3, -1/3, 2/3, -1/3)[:flavors])
    # the heavier quarks are decoupled at their masses
    start, mass = {3: (s.q.a3c, s.q.mc), 4: (s.q.a4b, s.q.mb)}[flavors]
    rates = (borrowed.hadron_series(run_qcd(start, mass, E, flavors)[0], flavors) for E in energies)
    return ways*sum(w*rate for w, rate in zip(weights, rates))/sum(weights)


def neutrino_on_electron(s):
    """the cross section of nu_mu e -> mu nu_e over the neutrino's energy, 2 G_F^2 m_e/pi."""
    return 2*(1/(sqrt(2)*s.v**2))**2/pi
