"""rests: which values rest on which borrowed numbers. A value rests on an entry of theory/borrowed.py if a change of
the entry by 1% moves it by more than a tenth of the larger uncertainty, ours or that of the measurement, or by more
than 0.1% of itself. RESTS lists the values for each entry, and compute() finds this list anew. UNTOUCHED lists the
values that no borrowed number moves at all.
"""
from theory import borrowed, cosmology, running, uncertainties
from theory.solution import Solution
from .compare import error_beside
from .measured import LATEST, PIVOT
from .values import of_the_hadrons, of_the_sky


KINDS = ('loops', 'lattice', 'network', 'model')
RESTS = {
    'mN_t0': ('M_Z m_s dalpha_had M_W Z_width AFB_l dm_d dm_s Bs_mumu eps_K tau_lifetime Lambda Sigma Xi Omega '
              'Xi* eta eta_prime K* omega phi pi+ K+ m_n-m_p Sigma-_Sigma+ Xi-_Xi0 f_pi g_A a_0^2 a_mu '
              'B_to_s_gamma R_Dst r_pi r_E_p r_M_p r_M_n r2_E_n tau_pi0 tau_pi+ tau_n B_to_tau_nu tau_B0 '
              'tau_Bc helium'),
    'fpi_t0': 'dm_d dm_s Bs_mumu eps_K eta eta_prime phi f_pi a_0^2 tau_pi0 tau_pi+ B_to_tau_nu',
    'kaon_line': 'dm_d dm_s Bs_mumu eps_K Lambda Sigma Xi Omega Xi* eta K* phi K+ r2_E_n tau_pi+ B_to_tau_nu',
    'pion_line': 'dm_s Bs_mumu pi+ g_A a_0^2 r2_E_n tau_pi0 tau_pi+ tau_n B_to_tau_nu helium',
    'hvp': ('M_Z alpha_s v m_s dalpha_had M_W angle_colliders A_l_LEP A_l_SLD Z_width Z_hadrons AFB_l AFB_b '
            'AFB_c Bs_mumu eps_K Q_W_proton pi+ K+ J/psi Upsilon m_n-m_p Sigma-_Sigma+ a_0^2 B_to_s_gamma '
            'R_Dst tau_pi0 tau_pi+ K_to_pi_nunu tau_B0 tau_Bc'),
    'hvp_Q0': 'M_Z m_s dalpha_had M_W Z_width AFB_l B_to_s_gamma tau_pi+ tau_B0 tau_Bc',
    'hvp_high': ('M_Z alpha_s v m_s m_t dalpha_had M_W angle_colliders A_l_LEP A_l_SLD Z_width Z_hadrons AFB_l '
                 'AFB_b AFB_c dm_s Bs_mumu eps_K H_width t_width Q_W_proton eta pi+ K+ J/psi Upsilon m_n-m_p '
                 'Sigma-_Sigma+ Xi-_Xi0 a_0^2 B_to_s_gamma R_D R_Dst tau_pi0 tau_pi+ K_to_pi_nunu B_to_tau_nu '
                 'tau_B0 tau_Bc'),
    'tau_ud': 'tau_lifetime',
    'scattering_next': 'omega_b theta_MC lithium',
    'c_sph': ('omega_b theta_MC S_8 deuterium lithium Omega_m forest_power D_V_0.295 D_M_0.510 D_H_0.510 '
              'D_M_0.706 D_H_0.706 D_M_0.934 D_H_0.934 D_M_1.321 D_H_1.321 D_M_1.484 D_H_1.484 D_M_2.330 '
              'D_H_2.330'),
    'g_energy': ('omega_b omega_c theta_MC H_0 S_8 deuterium lithium Omega_m forest_power forest_slope '
                 'D_V_0.295 D_M_0.510 D_M_0.706 D_M_0.934'),
    'g_entropy': ('omega_b omega_c theta_MC H_0 S_8 deuterium lithium Omega_m forest_power forest_slope '
                  'D_V_0.295 D_M_0.510 D_M_0.706 D_M_0.934 D_H_2.330'),
    'g_today': ('omega_b omega_c theta_MC H_0 S_8 deuterium lithium Omega_m forest_power forest_slope '
                'D_V_0.295 D_M_0.510 D_M_0.706 D_M_0.934 D_H_2.330'),
    'N_eff': ('N_eff theta_MC D_V_0.295 D_M_0.510 D_H_0.510 D_M_0.706 D_H_0.706 D_M_0.934 D_M_1.321 D_M_1.484 '
              'D_M_2.330 D_H_2.330'),
    'fBs_fpi': 'Bs_mumu B_to_tau_nu',
    'fBsB_fpi': 'dm_d dm_s',
    'xi_B': 'dm_d',
    'fK_fpi': 'eps_K',
    'B_K': 'eps_K',
    'Bs_line': 'dm_s Bs_mumu B_to_tau_nu',
    'Bd_line': 'dm_d R_D R_Dst B_to_tau_nu',
    'eta_B': 'dm_d dm_s',
    'eta_tt': 'eps_K',
    'eta_ut': 'eps_K',
    'muon_pair': 'Bs_mumu',
    'muon_pair_qed': 'Bs_mumu',
    'gamma_45': 'm_H',
    'w_mass': ('M_Z alpha_s v m_s M_W W_width angle_colliders A_l_LEP A_l_SLD Z_width Z_hadrons AFB_l AFB_b '
               'AFB_c dm_d dm_s Bs_mumu eps_K H_width t_width Q_W_proton K+ J/psi Upsilon m_n-m_p '
               'Sigma-_Sigma+ a_0^2 B_to_s_gamma R_Dst tau_pi0 tau_pi+ K_to_pi_nunu tau_B0 tau_Bc'),
    'higgs_quartic': 'M_Z v m_H M_W Z_hadrons H_width',
    'landau_vev': 'dm21 dm31 m_beta^2 theta_MC',
    'sm_yukawa_two': 'M_Z v m_H dm31 H_width',
    'higgs_field_23': 'v',
    'z_pole': 'Z_width Z_hadrons R_l R_b R_c',
    'w_quarks': 'W_width W_to_lnu',
    'w_loops': 'W_width',
    'top_width': 't_width',
    'higgs_width': 'H_width',
    'positronium': 'orthoPs',
    'Lambda_N': 'Lambda',
    'Sigma_N': 'Sigma',
    'Xi_N': 'Xi Delta Sigma* Xi* rho K*',
    'Omega_N': 'Omega',
    'Delta_Xi': 'Delta',
    'SigmaS_Xi': 'Sigma*',
    'XiS_Xi': 'Xi*',
    'Kstar_Xi': 'K*',
    'w0_t0': 'omega a_mu',
    'rho_Xi': 'rho',
    'eta_fpi': 'eta',
    'etap_fpi': 'eta_prime',
    'phi_fpi': 'phi',
    'omega_w0': 'omega',
    'Jpsi_mc': 'J/psi',
    'Ups_mb': 'Upsilon',
    'split_qcd': 'm_n-m_p',
    'split_S': 'Sigma-_Sigma+',
    'split_X': 'Xi-_Xi0',
    'light_X': 'Xi-_Xi0',
    'split_qed': 'm_n-m_p',
    'g_A': 'g_A tau_n deuterium lithium helium',
    'axial_rc': 'tau_n deuterium lithium helium',
    'g_T': 'g_T',
    'c1_mN': 'c_1',
    'spin_quarks': 'proton_spin',
    'mu_p': 'mu_p',
    'mu_n': 'mu_n',
    'rE_p': 'r_E_p',
    'rM_p': 'r_M_p',
    'rM_n': 'r_M_n',
    'r2_n': 'r2_E_n',
    'r_pi': 'r_pi',
    'a02': 'a_0^2',
    'pi0_amplitude': 'tau_pi0',
    'em_pion': 'tau_pi+',
    'amu_qed': 'a_mu',
    'amu_hvp': 'a_mu',
    'fBs_fB': 'B_to_tau_nu',
    'R_D': 'R_D',
    'R_Dst': 'R_Dst',
    'X_s_gamma': 'B_to_s_gamma',
    'kappa_plus': 'K_to_pi_nunu',
    'X_top': 'K_to_pi_nunu',
    'P_charm': 'K_to_pi_nunu',
    'A0_phase': 'eps_prime',
    'A2_phase': 'eps_prime',
    'iso_lead': 'eps_prime',
    'A0_A2': 'eps_prime',
    'tauB0': 'tau_B0',
    'rP': 'tau_B+/B0',
    'rS': 'tau_Bs/B0',
    'rL': 'tau_Lb/B0',
    'tauBc': 'tau_Bc',
    'sigma8': 'S_8',
    'last_scattering': 'theta_MC',
    'cmb_ruler': ('D_V_0.295 D_M_0.510 D_H_0.510 D_M_0.706 D_H_0.706 D_M_0.934 D_H_0.934 D_M_1.321 D_H_1.321 '
                  'D_M_1.484 D_H_1.484 D_M_2.330 D_H_2.330'),
    'ps_triplet': 'Ps_hfs',
    'ps_1s_2s': 'Ps_1S2S',
    'ps_2s_2p0': 'Ps_2S2P0',
    'ps_2s_2p1': 'Ps_2S2P1',
    'ps_2s_2p2': 'Ps_2S2P2',
    'ps_2s_1p1': 'Ps_2S1P1',
    'uranium_shift': 'uranium',
    'angle_zero': 'angle_cesium',
    'angle_moller': 'angle_E158',
    'proton_weak_charge': 'Q_W_proton',
    'deuterium_yeh': 'deuterium',
    'deuterium_pitrou': 'deuterium',
    'lithium_pitrou': 'lithium',
    'helium': 'helium',
    'forest_power': 'forest_power',
    'forest_slope': 'forest_slope',
}
UNTOUCHED = ('alpha theta_bar G m_mu m_p V_ud H_to_bb H_to_WW H_to_ZZ H_to_tautau H_to_gammagamma H_to_mumu '
             'gallium reactors d_e antiproton neutron_charge alpha_dot Michel_rho Michel_eta Michel_delta '
             'Michel_xi antihydrogen free_fall self_bound_fall redshift delay delay_shape periapsis geodetic '
             'dragging shadow orbital_decay preferred_frame G_dot memory wide_binaries ringing_damping '
             'ringing_tone dipole rotation Omega_k A_L')


def of(key):
    """the borrowed entries on which a value rests."""
    return [entry for entry, users in RESTS.items() if key in users.split()]


def users(entry):
    """the values that rest on an entry."""
    return RESTS.get(entry, 'no value')


def kind(key):
    """the kinds of borrowed numbers on which a value rests."""
    found = {borrowed.TABLE[entry].kind for entry in of(key)}
    return ', '.join(k for k in KINDS if k in found) or ('nothing' if key in UNTOUCHED.split() else 'little')


def turn(ours, name):
    """all values with one entry changed by 1%."""
    with uncertainties.turned(name, 0.01):
        if name in borrowed.HADRONS:
            out = of_the_hadrons(ours.s)
            out.update(of_the_sky(ours.s, ours.sky, ours.perturbations, out['tau_n']))
            return out
        running.forget_reference()
        mine = ours.perturbations
        ours.perturbations = cosmology.Perturbations().spectrum(PIVOT) if name.startswith('g_') else mine
        try:
            return ours.all_of(Solution(near=ours.s, **ours.how))
        finally:
            ours.perturbations = mine


def compute(ours):
    """(RESTS, UNTOUCHED) anew."""
    found, own, touched = {}, ours.uncertainty(), set()
    limit = {k: min(0.1*max(own[k], error_beside(LATEST[k], x, k)), 1e-3*abs(x) or 1.0)
             for k, x in ours.values.items() if k in LATEST}
    for name in borrowed.TABLE:
        after = turn(ours, name)
        here = [k for k, x in after.items() if k in LATEST and abs(x - ours.values[k]) > limit[k]]
        if here:
            found[name] = ' '.join(here)
        touched |= {k for k, x in after.items() if abs(x - ours.values[k]) > 1e-9*abs(ours.values[k])}
    running.forget_reference()
    return found, ' '.join(k for k in LATEST if k not in touched)
