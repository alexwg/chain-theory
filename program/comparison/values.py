"""values: our values in the units of the measurements, with our own uncertainties. The mass of the electron and the
date enter here. Where a comparison takes a measured number on both sides, measured.py lists it.
"""
import math
from collections import namedtuple
from math import hypot, log, sqrt

from scipy.integrate import quad

from theory import borrowed, cosmology, decays, hadrons, mixing, uncertainties
from theory.counts import ALPHA, PROTON
from theory.solution import Solution
from .measured import (BIT_SCALE_BY_G, BS_LIFETIME, B_LIFETIME, DESI, EV, GEV, HBAR, HBARC, KAON_EPSILON,
                       KAON_OMEGA, KAON_PHASE, KAON_SPLIT, KE3, MEV, MPC, NEUTRON_PHASE, NEUTRON_SPLIT, NEWTON,
                       PIVOT, R_WEIGHTS, T_NOW, T_NOW_ERROR, URANIUM_SIZE)

TWO_GEV = 2/GEV                     # the scale at which the quarks' masses are quoted
PER_SECOND = GEV/HBAR
FM = HBARC*1e13/GEV

Row = namedtuple('Row', 'key label group')
CONSTANTS, FOLLOW, FURTHER = 'the 30 constants', 'the 30 that follow', 'the 135 further values'

LABELS = {'the 30 constants': {'alpha': '1/alpha(0)', 'M_Z': 'M_Z (GeV)', 'alpha_s': 'alpha_s(M_Z)',
                               'theta_bar': 'theta-bar (1e-10)', 'G': 'G (1e-11 m^3/kg/s^2)', 'v': 'v (GeV)',
                               'm_H': 'm_H (GeV)', 'm_mu': 'm_mu/m_e', 'm_tau': 'm_tau (MeV)',
                               'm_u/m_d': 'm_u/m_d', 'm_s/m_ud': 'm_s/m_ud', 'm_s': 'm_s at 2 GeV (MeV)',
                               'm_c/m_s': 'm_c/m_s', 'm_b/m_s': 'm_b/m_s', 'm_t': 'm_t (GeV)', 'V_us': '|V_us|',
                               'V_cb': '|V_cb|', 'V_ub': '|V_ub|', 'phi_3': 'phi_3 (degrees)',
                               'dm21': 'Dm^2_21 (1e-5 eV^2)', 'dm31': 'Dm^2_31 (1e-3 eV^2)',
                               's12': 'sin^2 theta_12', 's13': 'sin^2 theta_13', 's23': 'sin^2 theta_23',
                               'delta': 'delta (degrees)', 'omega_b': 'omega_b', 'omega_c': 'omega_c',
                               'theta_MC': '100 theta_MC', 'A_s': '1e9 A_s', 'n_s': 'n_s'},
          'the proton': {'m_p': 'm_p/m_e'}, 'the electroweak fit': {'dalpha_had': 'Delta alpha_had(M_Z)',
        'M_W': 'M_W (GeV)', 'W_width': 'Gamma_W (GeV)', 'W_to_lnu': 'B(W -> l nu)',
        'angle_colliders': 's_eff^2, hadron colliders', 'angle_QFB': 's_eff^2, Q_FB', 'A_l_LEP': 'A_l, LEP',
        'A_l_SLD': 'A_l, SLD', 'Z_width': 'Gamma_Z (GeV)', 'Z_hadrons': 'sigma_had (nb)', 'R_l': 'R_l',
        'AFB_l': 'A_FB^l', 'R_b': 'R_b', 'R_c': 'R_c', 'AFB_b': 'A_FB^b', 'AFB_c': 'A_FB^c', 'A_b': 'A_b',
        'A_c': 'A_c', 'A_strange': 'A_s'}, 'the fit of the mixing': {'V_ud': '|V_ud|', 'V_cd': '|V_cd|',
        'V_cs': '|V_cs|', 'sin2phi_1': 'sin 2 phi_1', 'phi_2': 'phi_2 (degrees)', 'phi_s': 'phi_s (rad)',
        'dm_d': 'Delta m_d (1/ps)', 'dm_s': 'Delta m_s (1/ps)', 'Bs_mumu': 'B(B_s -> mu mu) (1e-9)',
        'eps_K': '|epsilon_K| (1e-3)'}, 'hadrons': {'Lambda': 'Lambda (MeV)',
                                                    'Sigma': 'Sigma, without light (MeV)',
                                                    'Xi': 'Xi, without light (MeV)',
                                                    'Omega': 'Omega-, without light (MeV)',
                                                    'Delta': 'Delta (MeV)', 'Sigma*': 'Sigma*+ (MeV)',
                                                    'Xi*': 'Xi*0 (MeV)', 'eta': 'eta (MeV)',
                                                    'eta_prime': "eta' (MeV)", 'rho': 'rho0 (MeV)',
                                                    'K*': 'K*+ (MeV)', 'omega': 'omega (MeV)',
                                                    'phi': 'phi (MeV)', 'pi+': 'pi+ (MeV)', 'K+': 'K+ (MeV)',
                                                    'J/psi': 'J/psi (MeV)', 'Upsilon': 'Upsilon (MeV)',
                                                    'm_n-m_p': 'm_n - m_p (MeV)',
                                                    'Sigma-_Sigma+': 'Sigma- less Sigma+ (MeV)',
                                                    'Xi-_Xi0': 'Xi- less Xi0 (MeV)',
                                                    'g_A': 'g_A, less the photons',
                                                    'mu_p': "the proton's moment",
                                                    'mu_n': "the neutron's moment",
                                                    'g_T': "the nucleon's tensor charge", 'c_1': 'c_1 (1/GeV)',
                                                    'proton_spin': "the quarks' share of the proton's spin",
                                                    'Q': 'Q of the light quarks', 'f_pi': 'f_pi (MeV)',
                                                    'a_0^2': 'a_0^2 M_pi', 'r_pi': 'r(pi) (fm)',
                                                    'r_E_p': 'r_E(p) (fm)', 'r2_E_n': '<r_E^2>(n) (fm^2)',
                                                    'r_M_p': 'r_M(p) (fm)', 'r_M_n': 'r_M(n) (fm)',
                                                    'a_mu': "the muon's moment, a_mu (1e-11)"},
          'decays': {'tau_pi0': 'tau(pi0) (1e-17 s)', 'tau_pi+': 'tau(pi+) (ns)', 'tau_n': 'tau_n (s)',
                     'K_to_pi_nunu': 'B(K+ -> pi+ nu nu) (1e-11)', 'B_to_tau_nu': 'B(B+ -> tau+ nu) (1e-4)',
                     'eps_prime': "epsilon'/epsilon (1e-4)", 'B_to_s_gamma': 'B(B -> X_s gamma) (1e-4)',
                     'R_D': 'R(D)', 'R_Dst': 'R(D*)', 'tau_B0': 'tau(B0) (ps)', 'tau_B+/B0': 'tau(B+)/tau(B0)',
                     'tau_Bs/B0': 'tau(B_s)/tau(B0)', 'tau_Lb/B0': 'tau(Lambda_b)/tau(B0)',
                     'tau_Bc': 'tau(B_c) (ps)', 'Michel_rho': 'rho, muon decay',
                     'Michel_eta': 'eta, muon decay', 'Michel_delta': 'delta, muon decay',
                     'Michel_xi': 'xi P_mu, muon decay', 'tau_mu/e': 'tau -> mu over tau -> e',
                     'tau_lifetime': 'tau lifetime (fs)', 't_width': 'Gamma_t (GeV)'},
          'particles, neutrinos': {'m_t/m_b': 'm_t/m_b at m_t', 'V_tb': '|V_tb|', 'H_width': 'Gamma_H (MeV)',
                                   'H_to_bb': 'H -> b b, over the SM', 'H_to_WW': 'H -> W W, over the SM',
                                   'H_to_ZZ': 'H -> Z Z, over the SM',
                                   'H_to_tautau': 'H -> tau tau, over the SM',
                                   'H_to_gammagamma': 'H -> gamma gamma, over the SM',
                                   'H_to_mumu': 'H -> mu mu, over the SM', 'angle_cesium': 's^2(0), cesium',
                                   'angle_E158': 's^2(161 MeV), E158', 'Q_W_proton': 'Q_W(p), Qweak',
                                   'nu_mu_e': 'sigma(nu_mu e -> mu nu_e)/E (1e-42 cm^2/GeV)',
                                   'R_7_10.5': 'R, 7 to 10.5 GeV', 'R_3.1_3.7': 'R, 3.1 to 3.7 GeV',
                                   'gallium': 'neutrinos on gallium, six runs',
                                   'reactors': "the neutrinos' rate at reactors, over the expected",
                                   'm_beta^2': 'm_beta^2 (eV^2)', 'd_e': 'd_e (1e-30 e cm)',
                                   'antiproton': "the antiproton's q/m over the proton's, in size, less one (1e-11)",
                                   'neutron_charge': "the neutron's charge (1e-21 e)",
                                   'alpha_dot': 'the drift of alpha (1e-19/yr)'},
          'atoms': {'paraPs': 'para-positronium, rate (1/us)', 'orthoPs': 'ortho-positronium, rate (1/us)',
                    'Ps_hfs': 'positronium, triplet over singlet, 1S (GHz)',
                    'Ps_1S2S': 'positronium, 1 3S1 to 2 3S1 (MHz)',
                    'Ps_2S2P0': 'positronium, 2 3S1 to 2 3P0 (MHz)',
                    'Ps_2S2P1': 'positronium, 2 3S1 to 2 3P1 (MHz)',
                    'Ps_2S2P2': 'positronium, 2 3S1 to 2 3P2 (MHz)',
                    'Ps_2S1P1': 'positronium, 2 3S1 to 2 1P1 (MHz)',
                    'uranium': 'U91+, 1S shift beyond Dirac (eV)'},
          'gravity': {'antihydrogen': 'antihydrogen, a_g/g', 'free_fall': 'free fall, eta (1e-15)',
                      'self_bound_fall': 'fall of self-bound bodies (1e-6)',
                      'redshift': 'redshift, Galileo and S2 (1e-5)', 'delay': 'delay, gamma - 1 (1e-5)',
                      'delay_shape': 'delay, shape, double pulsar, over GR',
                      'periapsis': 'periapsis, Mercury and S2, beta - 1 (1e-5)',
                      'geodetic': 'geodetic, over GR', 'dragging': 'dragging, over GR',
                      'shadow': 'shadow of Sgr A*', 'orbital_decay': 'orbital decay, double pulsar, over GR',
                      'preferred_frame': 'alpha_1 (1e-5)', 'G_dot': 'the drift of G (1e-15/yr)',
                      'memory': "the waves' memory, over GR", 'wide_binaries': 'wide binaries, over Newton',
                      'ringing_damping': 'ringing of black holes, damping, over GR',
                      'ringing_tone': 'ringing of black holes, tone'},
          'the early universe': {'deuterium': 'D/H (1e-5)', 'helium': 'Y_p',
                                 'lithium': '7Li/H in the oldest stars (1e-10)', 'N_eff': 'N_eff',
                                 'rotation': "the polarization's rotation (degrees)", 'Omega_k': 'Omega_k',
                                 'r': 'r', 'running': 'the running of n_s', 'f_NL_local': 'f_NL, local',
                                 'f_NL_equilateral': 'f_NL, equilateral', 'A_L': 'A_L',
                                 'dipole': 'the dipole of distant quasars, over that of our motion'},
          'the later universe': dict({'H_0': 'H_0, direct (km/s/Mpc)', 'Omega_m': 'Omega_m, supernovae',
                                      'S_8': 'S_8, lensing of galaxies',
                                      'forest_power': 'Lyman-alpha forest, power at z = 3',
                                      'forest_slope': 'Lyman-alpha forest, slope',
                                      'streaming': 'the streaming of galaxies'},
                                     **{'%s_%s' % (d, z): '%s/r_d at z = %s' % (d, z) for z, row in DESI.items()
                                        for d in (('D_V',) if len(row) == 2 else ('D_M', 'D_H'))})}
ROWS = [Row(key, label, group) for group, labels in LABELS.items() for key, label in labels.items()]
GROUP_OF = {row.key: row.group for row in ROWS}
LISTS = {CONSTANTS: ('the 30 constants',), FOLLOW: ('the proton', 'the electroweak fit',
                                                    'the fit of the mixing')}
LISTS[FURTHER] = tuple(g for g in LABELS if g not in LISTS[CONSTANTS] + LISTS[FOLLOW])

# ratios to the Standard Model or to general relativity, and differences from them, where the theory gives exactly one
# or zero
ONE = ('H_to_bb', 'H_to_WW', 'H_to_ZZ', 'H_to_tautau', 'H_to_gammagamma', 'H_to_mumu', 'gallium', 'Michel_xi',
       'antihydrogen', 'delay_shape', 'geodetic', 'dragging', 'orbital_decay', 'memory', 'wide_binaries',
       'ringing_damping', 'ringing_tone', 'reactors', 'dipole', 'A_L')
ZERO = ('theta_bar', 'd_e', 'antiproton', 'neutron_charge', 'alpha_dot', 'Michel_eta', 'free_fall',
        'self_bound_fall', 'redshift', 'delay', 'periapsis', 'shadow', 'preferred_frame', 'G_dot', 'rotation',
        'Omega_k')
# the uncertainty of a value from the last order that its formula leaves out, in the units of the value, where no
# shift in uncertainties.py includes it. For the lifetime of the tau it is the lattice's error and the isospin
# breaking, 1% of R_tau, that the lattice leaves out. For dm_d it is the ratio xi of lattice QCD, 1.0%; for eps_K, the loops of the
# top and the charm quark with the long-distance part, B_K, the electroweak loops, dimension eight, and the neutral
# kaon.
SERIES = dict(
    m_tau=0.003, Z_width=4e-4, Z_hadrons=6e-3, R_l=6e-3, R_b=1e-4, R_c=5e-5, W_width=1e-3, W_to_lnu=2.5e-4,
    tau_lifetime=hypot(1.66, 1.89), t_width=0.013, M_W=4e-3, paraPs=0.018, orthoPs=1.9e-5, s12=8e-6, Bs_mumu=0.078,
    dm_d=0.0094,
    eps_K=hypot(0.0855, 0.0167, 0.0059, 0.0064, 0.0025),
    angle_cesium=2e-4, angle_E158=2e-4, Q_W_proton=9e-4)


# --- our values, grouped by what they need ---------------------------------------------------------------------
def neutron_phase(split):
    """the phase space of the neutron at a splitting m_n - m_p in MeV: the integral over the electron's spectrum with
    Fermi's function, over its value at the measured splitting, times the published phase space."""
    def f(D):
        def spectrum(E):
            k = sqrt(E*E - 1)
            y = 2*math.pi*ALPHA*E/k
            return k*E*(D - E)**2*y/(1 - math.exp(-y))
        return quad(spectrum, 1, D)[0]
    return NEUTRON_PHASE*f(split/MEV)/f(NEUTRON_SPLIT/MEV) if split > MEV else 0.0


def of_the_point(s):
    """all values that follow from a solution, except the hadrons and cosmology. m_c and m_b are no rows of the
    comparison, since m_s and the ratios include them."""
    r, V, nu, Z = s.quark_mass_ratios(TWO_GEV), abs(s.V), s.nu, s.Z
    phi_1, phi_2, phi_3, _, sin2phi_1 = mixing.triangle(s.V)
    W_width, W_share = decays.w_boson(s)
    dm_d, dm_s = mixing.mixing_of_b(s)
    para, ortho = decays.positronium_rates()
    per_ps, per_us = 1e-12*PER_SECOND, 1e-6*PER_SECOND
    low = s.s2 - borrowed.LOW_ANGLE_AT  # our weak angle at M_Z less the one of the low-energy fits
    slope = {k: getattr(borrowed.given, k) + borrowed.LOW_ANGLE_SLOPES[k]*low
             for k in borrowed.LOW_ANGLE_SLOPES}
    kaons = sqrt(2)*mixing.kaons_short(s)*GEV/KAON_SPLIT + mixing.kaons_long(s)
    levels = {k: x*GEV/HBAR/(2*math.pi)*1e-6 for k, x in decays.positronium_levels().items()}       # MHz
    return {'alpha': 1/ALPHA, 'M_Z': s.MZ*GEV, 'alpha_s': s.alpha_s, 'v': s.v*GEV,
            'G': s.newton*BIT_SCALE_BY_G**2*4*log(2)*NEWTON, 'm_H': s.Mh*GEV, 'm_mu': s.muon,
            'm_tau': s.m_tau*MEV, 'm_u/m_d': r['ud'], 'm_s/m_ud': r['s_ud'],
            'm_s': s.quark_mass('s', TWO_GEV)*MEV, 'm_c/m_s': r['cs'], 'm_b/m_s': r['bs'], 'm_t': s.Mt*GEV,
            'V_us': V[0, 1], 'V_cb': V[1, 2], 'V_ub': V[0, 2], 'phi_3': phi_3, 'dm21': nu['D21']*EV**2*1e5,
            'dm31': nu['D31']*EV**2*1e3, 's12': nu['s12'], 's13': nu['s13'], 's23': nu['s23'],
            'delta': nu['delta'], 'm_p': PROTON, 'dalpha_had': s.dhad, 'M_W': s.MW*GEV, 'W_width': W_width*GEV,
            'W_to_lnu': W_share, 'angle_colliders': Z['angle'], 'angle_QFB': Z['angle'], 'A_l_LEP': Z['Al'],
            'A_l_SLD': Z['Al'], 'Z_width': Z['width']*GEV, 'Z_hadrons': Z['sigma']*(HBARC/GEV)**2*1e33,
            'R_l': Z['Rl'], 'AFB_l': Z['FBl'], 'R_b': Z['Rb'], 'R_c': Z['Rc'], 'AFB_b': Z['FBb'],
            'AFB_c': Z['FBc'], 'A_b': Z['Ab'], 'A_c': Z['Ac'], 'A_strange': Z['As'], 'V_ud': V[0, 0],
            'V_cd': V[1, 0], 'V_cs': V[1, 1], 'sin2phi_1': sin2phi_1, 'phi_2': phi_2,
            'phi_s': mixing.phi_s(s.V), 'dm_d': dm_d*per_ps, 'dm_s': dm_s*per_ps,
            'Bs_mumu': mixing.b_to_muons(s)*1e9*BS_LIFETIME*PER_SECOND,
            'eps_K': math.sin(math.radians(KAON_PHASE))*kaons*1e3, 'm_t/m_b': r['tb'], 'V_tb': V[2, 2],
            'H_width': decays.higgs_width(s)[0]*MEV, 't_width': decays.top_width(s)*GEV,
            'tau_lifetime': 1e15/(decays.tau_width(s)*PER_SECOND), 'tau_mu/e': decays.tau_leptons(s),
            'paraPs': para*per_us, 'orthoPs': ortho*per_us, 'angle_cesium': slope['angle_zero'],
            'angle_E158': slope['angle_moller'], 'Q_W_proton': slope['proton_weak_charge'], 'Michel_rho': 3/4,
            'Michel_delta': 3/4, 'nu_mu_e': decays.neutrino_on_electron(s)*(HBARC/GEV)**2*1e42/GEV,
            'R_7_10.5': decays.hadron_rate(s, [E/GEV for E in borrowed.R_ABOVE], 4, R_WEIGHTS),
            'R_3.1_3.7': decays.hadron_rate(s, [E/GEV for E in borrowed.R_BELOW], 3),
            'm_beta^2': (nu['beta']*EV)**2, 'Ps_hfs': levels['ps_triplet']*1e-3, 'Ps_1S2S': levels['ps_1s_2s'],
            'Ps_2S2P0': levels['ps_2s_2p0'], 'Ps_2S2P1': levels['ps_2s_2p1'], 'Ps_2S2P2': levels['ps_2s_2p2'],
            'Ps_2S1P1': levels['ps_2s_1p1'], 'uranium': decays.positronium_levels()['uranium_shift']*EV
            + URANIUM_SIZE, 'N_eff': borrowed.given.N_eff, 'm_c': s.mc*GEV, 'm_b': s.mb*GEV}


def of_the_hadrons(s):
    """the hadrons, their decays, and the muon's moment."""
    x = hadrons.values(s)
    out = {ours: x[k]*MEV for ours, k in {'Lambda': 'Lambda', 'Sigma': 'Sigma', 'Xi': 'Xi', 'Omega': 'Omega',
                                          'Delta': 'Delta', 'Sigma*': 'SigmaS', 'Xi*': 'XiS', 'eta': 'eta',
                                          'eta_prime': 'etap', 'rho': 'rho', 'K*': 'Kstar', 'omega': 'omega',
                                          'phi': 'phi', 'pi+': 'pion', 'K+': 'kaon', 'J/psi': 'Jpsi',
                                          'Upsilon': 'Upsilon', 'm_n-m_p': 'split', 'Sigma-_Sigma+': 'split_S',
                                          'Xi-_Xi0': 'split_X', 'f_pi': 'f_pi'}.items()}
    out.update({ours: x[k] for ours, k in {'g_A': 'g_A', 'mu_p': 'mu_p', 'mu_n': 'mu_n', 'g_T': 'g_T',
                                           'proton_spin': 'spin', 'Q': 'Q', 'a_0^2': 'a02', 'a_mu': 'a_mu',
                                           'B_to_s_gamma': 'Xsg', 'R_D': 'R_D', 'R_Dst': 'R_Dst',
                                           'tau_B+/B0': 'rP', 'tau_Bs/B0': 'rS', 'tau_Lb/B0': 'rL'}.items()})
    out.update({ours: x[k]*FM for ours, k in {'r_pi': 'r_pi', 'r_E_p': 'rE_p', 'r_M_p': 'rM_p',
                                              'r_M_n': 'rM_n'}.items()})
    by_v = borrowed.V_PUBLISHED/GEV/s.v                     # the b hadrons' fits are in units of 1/v
    return dict(out, **{'c_1': x['c_1']/GEV, 'r2_E_n': x['r2_n']*FM**2, 'tau_pi0': x['tau_pi0']/PER_SECOND*1e17,
                        'tau_pi+': x['tau_pion']/PER_SECOND*1e9,
                        'tau_n': x['neutron']/PER_SECOND/neutron_phase(NEUTRON_SPLIT),
                        'K_to_pi_nunu': x['Knunu']*KE3*1e11,
                        'B_to_tau_nu': x['Btaunu']*B_LIFETIME*PER_SECOND*1e4,
                        'eps_prime': x['epsp']*KAON_OMEGA/(sqrt(2)*KAON_EPSILON)*1e4, 'tau_B0': x['tauB0']*by_v,
                        'tau_Bc': x['tauBc']*by_v})


def of_the_sky(s, sky, perturbations, tau_n, t=T_NOW):
    """the microwave background, the light elements, and the later universe."""
    late = cosmology.later(sky, t, perturbations, s.newton)
    elements = {k: x for k, (x, _) in cosmology.light_elements(sky.eta, tau_n).items()}
    out = {'f_BL': sky.left, 'omega_b': sky.ob, 'omega_c': sky.oc, 'theta_MC': 100*sky.look(t)['theta'],
           'H_0': late.pop('H0')*PER_SECOND*MPC/1e5, 'S_8': late.pop('S8')}
    return dict(out, **elements, **late)


def of_the_perturbations(perturbations):
    """the values that the spectrum of the perturbations gives."""
    return {'A_s': 1e9*perturbations['A'], 'n_s': perturbations['n'], 'r': perturbations['r'],
            'running': perturbations['running'], 'f_NL_local': perturbations['f_NL'],
            'f_NL_equilateral': perturbations['f_NL']}


class Ours:
    """all of our values at one solution, and their change with every uncertainty."""
    def __init__(self, scale='light', Ma=None):
        self.how = dict(scale=scale, Ma=Ma)
        self.s = Solution(**self.how)
        self.perturbations = cosmology.Perturbations().spectrum(PIVOT)
        self.sky = cosmology.Sky(self.s)
        self.values = self.all_of(self.s)

    def all_of(self, s, sky=None, t=T_NOW, scale=(1.0, 1.0)):
        """all values at one solution and one sky; scale: factors on the densities of baryons and of relics."""
        out = dict({k: 1.0 for k in ONE}, **{k: 0.0 for k in ZERO}, **of_the_point(s), **of_the_hadrons(s))
        sky = sky or cosmology.Sky(s)
        if scale != (1.0, 1.0):
            sky.ob, sky.oc = sky.ob*scale[0], sky.oc*scale[1]
            sky.settle()
        out.update(of_the_perturbations(self.perturbations))
        out.update(of_the_sky(s, sky, self.perturbations, out['tau_n'], t))
        return {k: float(x) for k, x in out.items()}

    def moves(self):
        """{cause: {value: change}}, for every uncertainty that several values share."""
        base, out = self.values, {}

        def add(cause, moved):
            out[cause] = {k: x - base[k] for k, x in moved.items() if x != base[k]}
        for name, (size, _) in uncertainties.SHIFTS.items():
            if name != 'lattice' or self.how['scale'] == 'lattice':
                add(name, self.all_of(Solution(shift={name: size}, near=self.s, **self.how)))
        for name, context in uncertainties.hadron_moves():
            with context:
                moved = of_the_hadrons(self.s)
                moved.update(of_the_sky(self.s, self.sky, self.perturbations, moved['tau_n']))
                add(name, moved)
        for name, change in uncertainties.BEGINNING.items():
            with uncertainties.turned(name, change):
                add(name, self.all_of(self.s))
        add('the start of the plasma', self.all_of(self.s, cosmology.Sky(self.s, uncertainties.LATE_START)))
        add("the plasma's states", self.all_of(self.s, scale=(1 + uncertainties.PLASMA,)*2))
        add('the time of the heat', self.all_of(self.s, scale=(1 + uncertainties.HEAT_TIME,)*2))
        add("the relics' first wave", self.all_of(self.s, scale=(1.0, 1 - uncertainties.FIRST_WAVE)))
        add("today's temperature", self.all_of(self.s, t=T_NOW*(1 + T_NOW_ERROR)))
        out['the last scattering'] = {'theta_MC': uncertainties.DRAG_FIT}
        out['what is never known'] = {'A_s': uncertainties.KNOWN_SHARE*base['A_s']}
        return out

    def uncertainty(self):
        """our own uncertainty of every value: all changes by shared causes, and its own series, in quadrature."""
        total = {k: SERIES.get(k, 0.0)**2 for k in self.values}
        for moved in self.moves().values():
            for k, x in moved.items():
                total[k] += x*x
        for k, (_, error) in cosmology.light_elements(self.sky.eta, self.values['tau_n']).items():
            total[k] += error**2
        for k, name in (('Ps_hfs', 'ps_triplet'), ('Ps_1S2S', 'ps_1s_2s'), ('Ps_2S2P0', 'ps_2s_2p0'),
                        ('Ps_2S2P1', 'ps_2s_2p1'), ('Ps_2S2P2', 'ps_2s_2p2'), ('Ps_2S1P1', 'ps_2s_1p1'),
                        ('uranium', 'uranium_shift')):
            entry = borrowed.TABLE[name]
            total[k] += (entry.error/entry.value*(self.values[k] - (URANIUM_SIZE if k == 'uranium' else 0)))**2
        return {k: sqrt(x) for k, x in total.items()}
