"""hadrons: the masses, charges, and radii of the hadrons, the neutron, the muon's moment, the rare decays, and the
lifetimes of the b hadrons (the paper's Secs. Hadrons and Decays; tab:hadrons, tab:s-further). The dynamics is that of
lattice QCD, as pure ratios, at our own quark masses and couplings. The mass of the proton, a count, stands in counts.

All values are in units of m_e, and s is a solution of the theory. Where a comparison takes a measured number on both
sides, the value here is without it, and comparison/values.py supplies it.
"""
from math import exp, log, pi, sqrt

import numpy as np
from scipy.integrate import quad

from . import borrowed
from .borrowed import TWO_GEV, given
from .counts import ALPHA, PROTON
from .masses import MUON
from .mixing import decay_constant_steps, fermi, meson_masses


def slopes(s, point, name):
    """the factor that carries a hadron's mass from the light quarks of a lattice to ours."""
    by_ud, by_s = borrowed.SIGMA[name]
    ud, strange = borrowed.quarks_at(point)
    return 1 + by_ud*(s.own[0]/ud - 1) + by_s*(s.own[1]/strange - 1)


def light_difference(s):
    """m_d - m_u at 2 GeV."""
    two = TWO_GEV/s.flow()
    return s.quark_mass('d', two) - s.quark_mass('u', two)


def baryons_and_vectors(s):
    """the masses of the octet and the decuplet from our proton, and those of the rho and the K* through the Xi."""
    N = 1 + s.bend
    xi = given.Xi_N*slopes(s, 'rqcd', 'Xi')/N
    out = {k: PROTON*getattr(given, k + '_N')*slopes(s, 'rqcd', k)/N for k in ('Lambda', 'Sigma', 'Omega')}
    out['Xi'] = PROTON*xi
    for k in ('Delta', 'SigmaS', 'XiS', 'rho', 'Kstar'):
        out[k] = PROTON*getattr(given, k + '_Xi')*given.Xi_N*slopes(s, 'rqcd', k)/N
    return out


def mesons(s):
    """the pion and the kaons with electromagnetism, the eta, the eta', the phi, and the omega, by our own light
    quarks."""
    unit = s.flow()
    ud, strange = s.own
    f_pi = s.f_pi()*unit
    there = borrowed.quarks_at('fpi')
    pion2, kaon2 = given.pion_line*ud, given.kaon_line*(ud + strange)
    d_pion, d_kaon = pion2 - given.pion_line*there[0], kaon2 - given.kaon_line*sum(there)
    d_eta = (4*d_kaon - d_pion)/3
    neutral = sqrt(pion2)/unit
    charged = sqrt(pion2/unit**2 + given.em_pion/unit*2*neutral)
    tilt = given.kaon_split*light_difference(s)*unit/2
    return dict(pi=neutral, pion=charged, kaon=sqrt(kaon2 + tilt + given.kaon_light)/unit,
                kaon0=sqrt(kaon2 - tilt + given.kaon0_light)/unit,
                eta=sqrt((given.eta_fpi*f_pi)**2 + d_eta)/unit,
                etap=sqrt((given.etap_fpi*f_pi)**2 + 2*d_kaon - d_eta)/unit,
                phi=given.phi_fpi*f_pi*slopes(s, 'fpi', 'phi')/unit,
                omega=given.omega_w0*sqrt(8)/given.w0_t0*slopes(s, 'fpi', 'omega')/unit)


def quarkonia(s):
    """the J/psi and the Upsilon, by our charm and bottom quarks."""
    # the lattice quotes its charm and bottom masses in the unit of the decay constant
    unit, scale = s.flow(), 1 + s.shifted('unit')
    c, b = borrowed.PLACE_C*scale, borrowed.PLACE_U*scale
    return dict(Jpsi=(given.Jpsi_mc*c + borrowed.SLOPE_C*(s.mc*unit - c))/unit,
                Upsilon=(given.Ups_mb*b + borrowed.SLOPE_U*(s.mb*unit - b))/unit)


def splittings(s):
    """m_n - m_p, Sigma- less Sigma+, and Xi- less Xi0: the part of m_d - m_u, and the electromagnetic part."""
    d = light_difference(s)
    return dict(split=given.split_qcd*d + given.split_qed/s.flow(), split_S=given.split_S*d,
                split_X=given.split_X*d + given.light_X/s.flow())


def axial_charge(s):
    """g_A without its radiative correction, at our own light quarks."""
    return given.g_A + borrowed.GA_SLOPE*(s.own[0]/borrowed.quarks_at('fpi')[0] - 1)


def nucleon_and_pion(s):
    """the charges, moments, and radii of the nucleon, and the pion's decay constant, scattering length, radius, and
    lifetimes."""
    unit, m = s.flow(), mesons(s)
    f, neutral, charged = s.f_pi(), m['pi'], m['pion']
    photons = 1 + 2*ALPHA/(3*pi)*(2*log(neutral) - 7/2)  # pi0 -> e+ e- gamma, 1.2% (Dalitz 1951)
    to_light = ALPHA**2*neutral**3/(32*pi**3*f**2)*given.pi0_amplitude**2*photons
    to_muon = (fermi(s)**2*abs(s.V[0, 0])**2*f**2*charged*MUON**2*(1 - (MUON/charged)**2)**2*(1
        + given.pi_photons)/(8*pi))
    return dict(g_A=axial_charge(s), g_T=given.g_T, c_1=given.c1_mN/PROTON, spin=given.spin_quarks,
                mu_p=given.mu_p, mu_n=given.mu_n, rE_p=given.rE_p*unit, rM_p=given.rM_p*unit,
                rM_n=given.rM_n*unit, r_pi=given.r_pi*unit, r2_n=given.r2_n*unit**2, f_pi=f,
                a02=given.a02*(charged/f/borrowed.PIPI_AT)**2, tau_pi0=1/to_light, tau_pion=1/to_muon)


def light_quarks_q(s):
    """Q of the light quarks: Q^2 = (m_s^2 - m_ud^2)/(m_d^2 - m_u^2)."""
    up, down, strange = (s.quark_mass(k, TWO_GEV/s.flow()) for k in 'uds')
    return sqrt((strange**2 - ((up + down)/2)**2)/(down**2 - up**2))


def polarization_power(u):
    """d ln a/d ln m_mu for the hadrons' share of the muon's moment, from the polarization of lattice QCD; u is the
    muon's mass in the lattice's unit."""
    share = lambda y: quad(lambda x: (1 - x)*borrowed.hvp_form(x*y/sqrt(1 - x)), 0, 1, epsrel=1e-8,
                           limit=300)[0]
    return log(share(1.02*u)/share(u/1.02))/(2*log(1.02))


def muon_moment(s):
    """a_mu in 1e-11, with the hadrons' share at our own muon and light quarks, in the lattice's unit w0."""
    u = MUON*s.flow()
    step = u*given.w0_t0/sqrt(8)/borrowed.HVP_AT
    pion = s.own[0]/borrowed.quarks_at('fpi')[0]  # the square of the pion's mass over the lattice's
    hadrons = given.amu_hvp*step**polarization_power(u)*pion**(borrowed.HVP_PION/2)
    return given.amu_qed + given.amu_weak + hadrons*(1 + given.amu_hvp_nlo) + given.amu_hlbl*step**2


def neutron_f_tau(s):
    """f tau of the neutron, with f the phase space."""
    ratio = axial_charge(s)*given.axial_rc
    return 2*pi**3/(fermi(s)**2*abs(s.V[0, 0])**2*(1 + 3*ratio**2)*(1 + given.box_V)*(1 + given.outer))


def b_to_tau(s):
    """the width of B+ -> tau nu."""
    m = meson_masses(s)
    f = given.fBs_fpi*s.carried('fBs')*s.f_pi()*decay_constant_steps(s, m)['Bs']/given.fBs_fB
    r = (s.m_tau/m['Bd'])**2
    return fermi(s)**2*m['Bd']*s.m_tau**2*(1 - r)**2*(f*abs(s.V[0, 2]))**2/(8*pi)


def b_to_s_gamma(s):
    """B(B -> X_s gamma) in 1e-4."""
    at = borrowed.PLACE_S
    kinetic = borrowed.KINETIC[0]*log(s.mb/s.v/at['mb']) + borrowed.KINETIC[1]*(s.alpha_s - at['als'])
    V = abs(s.V)
    return given.X_s_gamma*exp(5*kinetic)*(V[2, 1]*V[2, 2]/at['vts'])**2


def kaon_products(V):
    """(V_ts* V_td, V_cs* V_cd) in the phase in which V_us* V_ud is real."""
    u = np.conj(V[0, 1])*V[0, 0]
    return tuple(np.conj(V[i, 1])*V[i, 0]*(abs(u)/u) for i in (2, 1))


def kaon_to_neutrinos(s):
    """B(K+ -> pi+ nu nu) over B(K+ -> pi0 e+ nu)."""
    lam = abs(s.V[0, 1])
    top, charm = kaon_products(s.V)
    X = given.X_top*(s.Mt/s.v/borrowed.TOP_AT)**1.15
    P = borrowed.p_charm(s.mc/s.v, s.alpha_s, lam) + given.dP_charm
    amplitude = (top.imag/lam**5*X)**2 + (charm.real/lam*P + top.real/lam**5*X)**2
    alpha_Z = 1/s.photon.inv(s.MZ)
    return given.kappa_plus*lam**8*(alpha_Z/s.s2)**2*(1 - .003)*amplitude


def epsilon_prime(s):
    """sqrt2 |eps| Re(eps'/eps)/omega of the kaons, omega = Re A_2/Re A_0: the phase of our own mixing times the
    amplitudes of lattice QCD."""
    two = TWO_GEV/s.flow()
    up, down, strange = (s.quark_mass(k, two) for k in 'uds')
    top = kaon_products(s.V)[0]
    phase = abs((top/abs(s.V[0, 1]*s.V[0, 0])).imag)
    isospin = given.iso_lead*given.A0_A2*(down - up)/(strange - (up + down)/2)
    return given.A2_phase*phase/borrowed.EPS_AT[1] - given.A0_phase*phase/borrowed.EPS_AT[0]*(1 - isospin)


def decay_ratio(mB, mD, m_tau, star):
    """Gamma(B -> D(*) tau nu)/Gamma(B -> D(*) l nu), with one shape of the form factors in q^2/m_B^2. Only its change
    with the masses is used."""
    x, w = np.polynomial.legendre.leggauss(400)
    x, w = (x + 1)/2, w/2
    r, out = mD/mB, []
    for m in (m_tau, 1e-4*m_tau):
        lo, hi = m*m, (mB - mD)**2
        q2 = lo + (hi - lo)*x*x*(3 - 2*x)
        J = (hi - lo)*6*x*(1 - x)*w
        k = np.sqrt(np.maximum((mB**2 + mD**2 - q2)**2/(4*mB**2) - mD**2, 0))
        z, W = q2/mB**2, (mB**2 + mD**2 - q2)/(2*mB*mD)
        helicity = (1 - m*m/q2)**2
        if star:  # h_A1 falls as 1 - 1.2 (w - 1) + (w - 1)^2, R1 = 1.3, R2 = 0.85, R0 = 1.1
            h = 1 - 1.2*(W - 1) + 1.0*(W - 1)**2
            c = np.sqrt(np.maximum(W*W - 1, 0))
            across = np.sqrt(1 - 2*W*r + r*r)
            plus, minus = (across*(1 - i*np.sqrt((W - 1)/(W + 1))*1.3) for i in (1, -1))
            along, time = (1 - r) + (W - 1)*(1 - .85), c/(W + 1)*(1 + r)*1.1
            g = (helicity*c*(W + 1)**2*h**2*((1 + m*m/(2*q2))*(plus**2 + minus**2 + along**2)
                                             + 1.5*m*m/q2*time**2))
        else:
            f_plus, f_zero = 1/((1 - .70*z)*(1 - .3*z)), 1/(1 - .72*z)
            g = helicity*k*((1 + m*m/(2*q2))*mB**2*k*k*f_plus**2 + 3*m*m/(8*q2)*(mB**2 - mD**2)**2*f_zero**2)
        out.append(float((g*J).sum()))
    return out[0]/out[1]


def charged_current_ratios(s):
    """R(D) and R(D*) of lattice QCD, carried from the measured mesons to our own by the phase space."""
    unit = s.flow()
    at = {k: z*(1 + s.shifted('unit')) for k, z in borrowed.MES_AT.items()}
    B, D = meson_masses(s)['Bd'], (at['D'] + borrowed.SLOPE_D*(s.mc*unit - at['c']))/unit
    out = {}
    for name, step, star in (('R_D', 0.0, False), ('R_Dst', at['Dst'] - at['D'], True)):
        ours = decay_ratio(B, D + step/unit, s.m_tau, star)
        out[name] = getattr(given, name)*ours/decay_ratio(at['B'], at['D'] + step, at['tau'], star)
    return out


def b_lifetimes(s):
    """the lifetimes of the B0 and the B_c, in ps where v is 246.2196 GeV, and three ratios to that of the B0."""
    at = borrowed.PLACE_B
    moved = (log(s.mb/s.v/at['mb']), log(s.mc/s.v/at['mc']), s.alpha_s - at['als'],
             log(abs(s.V[1, 2])/at['vcb']))
    out = {k: getattr(given, k) + sum(c*x for c, x in zip(by, moved)) for k, by in borrowed.B_SLOPES.items()}
    out['tauB0'] += borrowed.DARWIN_SLOPE*given.darwin
    return out


def values(s):
    """every value of this file, by name."""
    out = dict(baryons_and_vectors(s), **mesons(s), **quarkonia(s), **splittings(s), **nucleon_and_pion(s),
               **charged_current_ratios(s), **b_lifetimes(s))
    out.update(Q=light_quarks_q(s), a_mu=muon_moment(s), neutron=neutron_f_tau(s), Btaunu=b_to_tau(s),
               Xsg=b_to_s_gamma(s), Knunu=kaon_to_neutrinos(s), epsp=epsilon_prime(s))
    return {k: float(x) for k, x in out.items()}
