"""measured: every measured number of the comparison, as of 28 December 2026, the date of the paper's data (AS_OF).
theory/ cannot import this file.

Each entry holds the value, its uncertainty upward and downward as published, whether this uncertainty rests in part
on a calculation (yes, part, or no), the source, and what was done to the published number. A source is a citation key
of the paper's bibliography, which references.py gives in full, or the arXiv number or journal of the work. Where a
source gives ranges of 1, 2, and 3 sigma, the ends of the three stand in the place of an uncertainty.

LATEST holds the values that the paper compares with (tab:s-newer). AVERAGE holds the published averages, where these
differ from the latest values.
"""
from collections import namedtuple
from math import hypot, log, sqrt


AS_OF = '28 December 2026'
Measured = namedtuple('Measured', 'value up down dagger source how')
LATEST, AVERAGE = {}, {}
YES, PART, NO = 'yes', 'part', 'no'


def _put(table, key, value, error, dagger, source, how):
    up, down = error if isinstance(error, tuple) else (error, error)
    table[key] = Measured(value, up, down, dagger, source, how)


def latest(key, value, error, dagger, source, how='as printed'):
    """one measured value; error: one number, or (up, down)."""
    _put(LATEST, key, value, error, dagger, source, how)


def average(key, value, error, source, how='as printed'):
    """the published average of a value, where it differs from the latest one."""
    _put(AVERAGE, key, value, error, LATEST[key].dagger, source, how)


# --- the units, and the date ----------------------------------------------------------------------------------
GEV = 0.51099895069e-3  # m_e c^2 in GeV (codata2022)
MEV, EV = 1e3*GEV, 1e9*GEV
HBAR, HBARC = 6.582119569e-25, 1.973269804e-14  # in GeV s and GeV cm (exact)
MPC = 3.0856775814913673e24  # in cm (exact)
# k T/m_e c^2 today (fixsen2009), and its relative error
T_NOW, T_NOW_ERROR = 2.7255*8.617333262e-14/GEV, 0.0006/2.7255
NEWTON, NEWTON_ERROR = 6.67430, 0.00015  # 1e-11 m^3 kg^-1 s^-2 (codata2022)
PLANCK_MASS = sqrt(1.054571817e-34*299792458/(NEWTON*1e-11))/9.1093837139e-31  # from it, in m_e
PIVOT = 0.05*HBARC/MPC/GEV/T_NOW  # the wave number 0.05/Mpc over the temperature
BIT_SCALE_BY_G = PLANCK_MASS/sqrt(4*log(2))  # the bit scale that the measured G gives


# --- measured numbers that stand on both sides of a comparison, where they cancel or define what is compared
KAON_SPLIT, KAON_PHASE = 3.484e-15, 43.52  # Delta m_K in GeV and phi_eps in degrees (pdg2026)
BS_LIFETIME = 1.622e-12  # 1/Gamma_H of the B_s in s (hflav2026osc)
NEUTRON_SPLIT = 1.29333251  # m_n - m_p in MeV, in the phase space of the neutron
NEUTRON_PHASE = 1.6887  # the phase space f at that splitting (czarnecki2018)
B_LIFETIME = 1.637e-12  # of the B+ in s (pdg2026)
KE3 = 0.0507  # B(K+ -> pi0 e+ nu) (pdg2026)
KAON_OMEGA, KAON_EPSILON = 1.479e-8/3.3201e-7, 2.228e-3  # Re A_2/Re A_0 and |eps| of the kaons (pdg2026)
URANIUM_SIZE = 198.5  # what the size of the nucleus adds to the 1S level of U91+, in eV (shabaev2019)
AS_BY_TAU = 1.8781, 0.0079  # 1e9 A_s e^(-2 tau) (omori2026), for the optical depth
# the weights of CLEO's seven energies, by the errors that the energies do not share (cleo2007, Table VII)
R_WEIGHTS = [1/(a*a + b*b) for a, b in ((0.033, 0.020), (0.019, 0.020), (0.024, 0.025), (0.005, 0.037),
                                        (0.004, 0.043), (0.006, 0.055), (0.003, 0.049))]
AT_90 = 1.644854  # the standard deviations that hold 90%
LAMBDA = 1.103e-52  # the cosmological constant in m^-2 (omori2026), for numbers of the paper's text
LAMBDA_ERROR = 0.02  # relative


# === THE THIRTY CONSTANTS =====================================================================================
latest('alpha', 137.035999177, 2.1e-8, PART, 'codata2022')
latest('M_Z', 91.1879, 0.0020, PART, 'pdg2026')
latest('alpha_s', 0.11851, 0.00049, YES, 'alpha2026, pdg2026',
       'mean of 0.11873(56), lattice QCD, and 0.1178(10), the world average without it')
average('alpha_s', 0.1180, 0.0009, 'pdg2026')
latest('theta_bar', 0.0, 0.7, YES, 'abel2020',
       'in 1e-10: d_n = 0.0(1.1)(0.2)e-26 e cm over 1.5e-16 e cm, the moment of lattice QCD for one unit')
latest('G', 6.674242, 6.67430*2.2e-5, NO, 'codata2022, nist2026g',
       'mean of 6.67430(15) and 6.67387(38), S = 1.05')
average('G', NEWTON, NEWTON_ERROR, 'codata2022')
latest('v', 246.21965, 6e-5, NO, 'pdg2026', '(sqrt2 G_F)^(-1/2) from G_F = 1.1663785(6)e-5 GeV^-2')
latest('m_H', 125.086, 0.0683, NO, 'cms2026mh, pdg2026',
       'the average, with the 125.13(10)(12) of CMS at 13 TeV in the place of its 125.78(26)')
average('m_H', 125.13, 0.11, 'pdg2026', 'S = 1.5')
latest('m_mu', 206.7682827, 4.6e-6, PART, 'codata2022')
latest('m_tau', 1776.93, 0.09, NO, 'pdg2026')
latest('m_u/m_d', 0.4773, 0.0149, YES, 'flag2024', 'mean of 0.465(24) and 0.485(19), four and three flavors')
latest('m_s/m_ud', 27.287, hypot(0.037, 0.011), YES, 'etmc2026ms, bazavov2018, flag2024',
       'mean of the latest calculation of every group, 27.332(37), less 0.045(11) for the mass '
       'of the lattice\'s pion')
average('m_s/m_ud', 27.268, 0.0895, 'flag2024',
        'mean of 27.227(81) and 27.42(12), S = 1.3, and -0.07% for the lattice\'s treatment of electromagnetism')
latest('m_s', 92.912, 0.40, YES, 'etmc2026ms, pdg2026', 'mean of the average with the later 93.0(1.9) MeV')
average('m_s', 92.9, 0.43, 'pdg2026', '0.7 at 90%, converted to one standard deviation')
latest('m_c/m_s', 11.739, 0.0314, YES, 'etmc2026ms, flag2024',
       'mean of the average with the later 11.666(61), and -0.18% for the photon cloud of the charm quark')
average('m_c/m_s', 11.747, 0.0295, 'flag2024', 'mean of 11.766(30) and 11.82(16), and -0.18% for the same cloud')
latest('m_b/m_s', 53.92, 0.12, YES, 'pdg2026',
       '53.88(12), +0.02% for electromagnetism and +0.05% for the loop of the bottom quark')
latest('m_t', 172.356, 0.4165, YES, 'pdg2026, atlas2026jpsi',
       'mean of the direct mass, 172.594(254), with 0.52 GeV for interpreting it as a pole mass, and of the '
       'pole mass from the production rates, 172.1(6)')
average('m_t', 172.356, 0.419, 'pdg2026', 'the same with the direct 172.60(27), S = 1.5')
latest('V_us', 0.224357, 0.000887, YES, 'pdg2026',
       'the average, with its half from K -> mu nu at the latest |V_ud|; S = 2.6')
average('V_us', 0.22431, 0.00085, 'pdg2026', 'S = 2.5')
latest('V_cb', 0.041994, 0.000772, YES, 'hflav2026nov, fael2026vcb, cms2026tcb, atlas2026tcb',
       'mean of the exclusive 40.34(62)e-3, the inclusive 42.32(30)e-3, and the decays of the top; S = 2.9')
average('V_cb', 0.0407, 0.0013, 'pdg2026', 'S = 3.7')
latest('V_ub', 0.0038887, 0.0001584, YES, 'belle2026vub, pdg2026',
       'the average with the later inclusive 4.01(11)(16)e-3')
average('V_ub', 0.00389, 0.00016, 'pdg2026')
latest('phi_3', 63.239, ((65.506, 67.749, 69.957), (60.962, 58.694, 56.45)), NO, 'hflav2026ut',
       'the difference in sigma is taken from the three ranges')
latest('dm21', 7.465, (0.072, 0.080), YES, 'bari2026')
latest('dm31', 2.5094, (0.0133, 0.0135), YES, 'bari2026', 'normal order')
latest('s12', 0.3047, (0.0056, 0.0054), YES, 'bari2026')
latest('s13', 0.02218, 0.00055, YES, 'bari2026')
latest('s23', 0.4908, ((0.5383, 0.5594, 0.5735), (0.4703, 0.4557, 0.4439)), YES, 'bari2026',
       'the difference in sigma is taken from the three ranges')
latest('delta', 213.5, ((241.7, 296.5, 351.2), (189.4, 165.6, 142.2)), YES, 'bari2026',
       'the difference in sigma is taken from the published profile')
latest('omega_b', 0.022485, 0.000095, YES, 'omori2026',
       '0.022445(95) times 1.00176: a hydrogen atom for each baryon, where the fit has 0.2454 of their mass '
       'bound in helium')
latest('omega_c', 0.1193, 0.0010, YES, 'omori2026')
latest('theta_MC', 1.04066, 0.00024, YES, 'omori2026',
       '1.04075(24) less 0.00009, for a hydrogen atom for each baryon')
latest('A_s', 2.1115, 0.0232, YES, 'omori2026', 'ln(1e10 A_s) = 3.050(11), with tau = 0.0587(58)')
latest('n_s', 0.9702, 0.0035, YES, 'omori2026')


# === WHAT FOLLOWS: THE PROTON AND THE STANDARD MODEL'S TWO GLOBAL FITS ========================================
latest('m_p', 1836.1526734241, 3.13e-8, PART, 'codata2022, alighanbari2025',
       'mean of 1836.152673426(32) and 1836.152673414(47), half correlated')
average('m_p', 1836.152673426, 3.2e-8, 'codata2022')
latest('dalpha_had', 0.027576, 0.00005, PART, 'dong2026, babar2026',
       '0.027633(43), its two pions replaced by the mean of all experiments, and its perturbative part at '
       'our alpha_s, +1.1e-5')
average('dalpha_had', 0.02760, 0.00010, 'davier2019')
latest('M_W', 80.3626, 0.0077, PART, 'pdg2026, cms2026wjet', 'the average without CDF II, with 80.83(55)')
average('M_W', 80.3625, 0.0077, 'pdg2026', 'without CDF II')
latest('W_width', 2.140, 0.050, NO, 'pdg2026', 'S = 1.7')
latest('W_to_lnu', 0.1088, 0.0006, NO, 'pdg2026')
latest('angle_colliders', 0.231522, 0.000193, PART, 'pdg2026, bodek2026',
       'the mean of Table 10.5 with the later 0.23154(24) from CMS data')
average('angle_colliders', 0.23149, 0.00022, 'pdg2026', 'Table 10.5')
latest('angle_QFB', 0.2324, 0.0012, PART, 'pdg2026', 'Table 10.5')
latest('A_l_LEP', 0.1465, 0.0033, NO, 'pdg2026', 'Table 10.5')
latest('A_l_SLD', 0.1513, 0.0021, NO, 'pdg2026', 'Table 10.5')
latest('Z_width', 2.4955, 0.0023, PART, 'pdg2026', 'Table 10.5')
latest('Z_hadrons', 41.480, 0.033, PART, 'pdg2026', 'Table 10.5')
latest('R_l', 20.767, 0.025, NO, 'pdg2026', 'Table 10.5')
latest('AFB_l', 0.0171, 0.0009, NO, 'pdg2026', 'Table 10.5')
latest('R_b', 0.21629, 0.00066, NO, 'pdg2026', 'Table 10.5')
latest('R_c', 0.1721, 0.0030, NO, 'pdg2026', 'Table 10.5')
latest('AFB_b', 0.0996, 0.0016, PART, 'pdg2026', 'Table 10.5')
latest('AFB_c', 0.0707, 0.0035, PART, 'pdg2026', 'Table 10.5')
latest('A_b', 0.923, 0.020, NO, 'pdg2026', 'Table 10.5')
latest('A_c', 0.670, 0.027, NO, 'pdg2026', 'Table 10.5')
latest('A_strange', 0.895, 0.091, NO, 'pdg2026', 'Table 10.5')
latest('V_ud', 0.97387, 0.00060, YES, 'wu2026vud, pdg2026',
       'mean of the nuclei, 0.9732(9), the neutron, 0.9745(9), and the pion, 0.9739(27)')
average('V_ud', 0.97367, 0.00032, 'pdg2026')
latest('V_cd', 0.2262, 0.0035, YES, 'besiii2026dpi, pdg2026',
       'mean of three determinations, with 1.009 and 1% for photons and the loop in the leptonic decays')
average('V_cd', 0.2247, 0.0031, 'pdg2026', '0.2247(22), and 1% for photons at long distance')
latest('V_cs', 0.9781, 0.0103, YES, 'besiii2026dk, besiii2026dstau, pdg2026',
       'mean of two determinations, with the same corrections')
average('V_cs', 0.969, 0.0109, 'pdg2026', '0.969(5), and 1% for photons at long distance')
latest('sin2phi_1', 0.719516, 0.0114, YES, 'cms2026s2b, belle2026s2b, hflav2026ut, debruyn2025',
       'mean of five, S = 1.14, and +0.0071(57) for the loops')
average('sin2phi_1', 0.7101, 0.0142, 'hflav2026ut', '0.7101(107), S = 1.22, and 0.0057 for the loops')
latest('phi_2', 85.5, (hypot(11.8, 0.5), hypot(4.7, 0.5)), YES, 'zlebcik2026, charles2017',
       '87.0 +11.8 -4.7, less 1.5(5) for the electroweak loops')
average('phi_2', 83.794, ((87.486, 92.841, 106.51), (80.743, 78.021, 75.483)), 'hflav2026ut',
        'the difference in sigma is taken from the three ranges')
latest('phi_s', -0.0598, 0.0167, YES, 'hflav2026osc, lhcb2026phis, debruyn2025',
       '-0.056(13) with the later -0.046(31), and the loops')
average('phi_s', -0.053, 0.0167, 'hflav2026osc', '-0.053(13), and 0.0105 for the loops')
latest('dm_d', 0.5069, 0.0019, NO, 'pdg2026')
latest('dm_s', 17.765, 0.006, NO, 'pdg2026')
latest('Bs_mumu', 3.32, (0.25, 0.23), PART, 'hflav2026nov, lhcb2026mumu')
average('Bs_mumu', 3.34, 0.27, 'pdg2026')
latest('eps_K', 2.228, 0.011, NO, 'pdg2026')


# === FURTHER VALUES: PARTICLES ================================================================================
latest('m_t/m_b', 59.5, (0.8, 0.6), YES, 'pdg2026',
       'the top from its cross section, 162.5 +2.1 -1.5 GeV, over 4.186(6) GeV, at the top\'s scale')
latest('V_tb', 1.002, 0.024, YES, 'pdg2026')
latest('H_width', 4.46, (1.39, 1.34), YES, 'atlas2026mu, cms2026gh', 'mean of 3.6 +2.1 -1.6 and 5.1 +2.0 -1.8')
average('H_width', 3.0, (1.5, 0.7), 'pdg2026')
latest('t_width', 1.42, (0.19, 0.15), YES, 'pdg2026', 'S = 1.4')
latest('tau_lifetime', 290.77, 0.14, NO, 'belle2026tau, pdg2026',
       'mean of 290.3(5) and the preliminary 290.81(10)(11)')
average('tau_lifetime', 290.3, 0.5, 'pdg2026')
latest('tau_mu/e', 0.973, 0.004, NO, 'pdg2026', 'the direct average, S = 1.6')
latest('paraPs', 7990.9, 1.7, NO, 'alramadhan1994')
latest('orthoPs', 7.0401, 0.0007, NO, 'kataoka2009', 'its mean')
for channel, value, error in (('bb', 0.94, 0.11), ('WW', 1.00, 0.08), ('ZZ', 1.02, 0.08),
                              ('tautau', 0.91, 0.09), ('gammagamma', 1.10, 0.06), ('mumu', 1.31, 0.29)):
    latest('H_to_' + channel, value, error, YES, 'pdg2026')
latest('angle_cesium', 0.2372, 0.0014, YES, 'pdg2026')
latest('angle_E158', 0.2403, 0.0013, PART, 'pdg2024')
latest('Q_W_proton', 0.0719, 0.0045, PART, 'pdg2024')
latest('nu_mu_e', 16.5, 0.9, NO, 'vilain1995')
latest('R_7_10.5', 3.549, 0.062, NO, 'cleo2007', 'the mean of its seven energies, by R_WEIGHTS')
latest('R_3.1_3.7', 2.204, 0.030, NO, 'kedr2019r')
latest('gallium', 0.835, hypot(0.030, 0.012), YES, 'barinov2022, elliott2026',
       'six runs, with the error of the cross section')
latest('reactors', 0.955, 0.0204, YES, 'giunti2026',
       'by the flux of CEA, 0.955 +0.020 -0.019 and 2.2 standard deviations; the error agrees with both')
latest('m_beta^2', -0.14, 0.13, NO, 'katrin2025')
latest('d_e', -1.3, 2.1, NO, 'roussy2023')
latest('antiproton', 0.3, 1.6, NO, 'borchert2022')
latest('neutron_charge', -0.2, 0.8, NO, 'pdg2026')
latest('alpha_dot', 1.8, 2.5, NO, 'filzinger2023')
latest('Michel_rho', 0.74979, 0.00026, NO, 'pdg2026')
latest('Michel_eta', 0.057, 0.034, NO, 'pdg2026')
latest('Michel_delta', 0.75047, 0.00034, NO, 'pdg2026')
latest('Michel_xi', 1.0009, 0.0007, NO, 'pdg2026', '1.0009 +0.0016 -0.0007')
latest('B_to_s_gamma', 3.49, 0.19, PART, 'misiak2026')
latest('R_D', 0.358, 0.024, PART, 'hflav2026')
latest('R_Dst', 0.278, 0.010, PART, 'hflav2026')
latest('tau_B0', 1.5113, 0.0027, NO, 'pdg2026')
latest('tau_B+/B0', 1.0832, 0.0034, NO, 'pdg2026')
latest('tau_Bs/B0', 1.003, 0.004, NO, 'pdg2026')
latest('tau_Lb/B0', 0.970, 0.006, NO, 'pdg2026')
latest('tau_Bc', 0.510, 0.009, NO, 'pdg2026')
latest('K_to_pi_nunu', 9.6, (1.9, 1.8), NO, 'na62_2024')
latest('B_to_tau_nu', 1.12, 0.19, NO, 'pdg2026')
latest('eps_prime', 16.6, 2.3, NO, 'pdg2026')


# === FURTHER VALUES: HADRONS AND ATOMS ========================================================================
latest('Lambda', 1115.683, 0.006, NO, 'pdg2026')
latest('Sigma', 1190.66, 0.12, YES, 'pdg2026, bali2023', 'without electromagnetism, by lattice QCD')
latest('Xi', 1316.9, 0.3, YES, 'pdg2026, bali2023', 'without electromagnetism, by lattice QCD')
latest('Omega', 1669.5, 3.0, YES, 'pdg2026, bali2023', 'without electromagnetism, by lattice QCD')
latest('Delta', 1232., 2., NO, 'pdg2026')
latest('Sigma*', 1382.83, 0.34, NO, 'pdg2026')
latest('Xi*', 1531.80, 0.32, NO, 'pdg2026')
latest('eta', 547.862, 0.017, NO, 'pdg2026')
latest('eta_prime', 957.78, 0.06, NO, 'pdg2026')
latest('rho', 775.26, 0.23, NO, 'pdg2026')
latest('K*', 891.88, 0.23, NO, 'pdg2026')
latest('omega', 782.66, 0.13, NO, 'pdg2026')
latest('phi', 1019.460, 0.016, NO, 'pdg2026')
latest('pi+', 139.57039, 0.00018, NO, 'pdg2026')
latest('K+', 493.677, 0.015, NO, 'pdg2026')
latest('J/psi', 3096.900, 0.006, NO, 'pdg2026')
latest('Upsilon', 9460.40, 0.10, NO, 'pdg2026')
latest('m_n-m_p', 1.2933325, 4e-7, NO, 'pdg2026')
latest('Sigma-_Sigma+', 8.08, 0.08, NO, 'pdg2026')
latest('Xi-_Xi0', 6.85, 0.21, NO, 'pdg2026')
latest('g_A', 1.250, 0.008, YES, 'cirigliano2022', 'without its radiative correction')
latest('mu_p', 2.79284734463, 8.2e-10, NO, 'pdg2026')
latest('mu_n', -1.91304276, 4.5e-7, NO, 'pdg2026')
latest('g_T', 0.548, hypot(0.076, (0.891 - 0.548)/2), YES, 'arXiv:2611.12745',
       '0.548 +0.076 -0.088, and half the distance to the fit with lattice QCD\'s constraint')
latest('c_1', -1.11, 0.03, YES, 'hoferichter2016')
latest('proton_spin', 0.32, 0.07, YES, 'compass2017')
latest('Q', 22.1, 0.7, YES, 'pdg2026')
latest('f_pi', 127.13, 0.13, PART, 'pdg2026', 'f_pi |V_ud|, which is what is measured; we divide it by our |V_ud|')
latest('a_0^2', -0.043, 0.005, YES, 'komatsubara2012')
latest('r_pi', 0.659, 0.004, YES, 'pdg2026')
latest('r_E_p', 0.8407, 0.0006, PART, 'pdg2026')
latest('r2_E_n', -0.1155, 0.0017, YES, 'pdg2026')
latest('r_M_p', 0.851, 0.026, YES, 'pdg2026')
latest('r_M_n', 0.864, 0.009, YES, 'pdg2026')
latest('a_mu', 116592071.5, 14.5, NO, 'muong2_2025')
latest('tau_pi0', 8.43, 0.13, NO, 'pdg2026')
latest('tau_pi+', 26.033, 0.005, NO, 'pdg2026')
latest('tau_n', 878.3, 0.4, NO, 'pdg2026')
latest('Ps_hfs', 203.3892, 0.0016, NO, 'ishida2014', 'the mean of all measurements, with its error scaled')
latest('Ps_1S2S', 1233607218.1, 2.8, NO, 'arXiv:2512.16018')
latest('Ps_2S2P0', 18501.02, hypot(0.57, 0.323, 4.0), NO,
       'Phys. Rev. Lett. 125, 073002; Phys. Rev. A 103, 042805; 104, 062810',
       'with the 4 MHz that its group estimates for reflections in the chamber')
latest('Ps_2S2P1', 13012.765, 0.840, NO, 'Phys. Rev. A 114, 062820; Phys. Rev. Lett. 71, 2887',
       'the mean of 13012.88(97) and 13012.42(1.68)')
latest('Ps_2S2P2', 8626.8, 1.0, NO, 'Phys. Rev. Lett. 136, 033001; 131, 043001; 71, 2887')
latest('Ps_2S1P1', 11180.0, 6.4, NO, 'Phys. Lett. A 177, 43')
latest('uranium', 460.2, 4.6, PART, 'gumberidze2005')


# === FURTHER VALUES: GRAVITY ==================================================================================
latest('antihydrogen', 0.75, hypot(0.13, 0.16), NO, 'anderson2023')
latest('free_fall', -1.5, hypot(2.3, 1.5), NO, 'touboul2022')
latest('self_bound_fall', 0.5, 0.9, NO, 'voisin2020')
latest('redshift', 0.2, 2.5, NO, 'delva2018, gravity2019')
latest('delay', 2.1, 2.3, NO, 'bertotti2003')
latest('delay_shape', 1.00009, 0.00018, NO, 'kramer2021')
latest('periapsis', -2.7, 3.9, NO, 'park2017, gravity2024')
latest('geodetic', 0.9994, 0.0028, NO, 'everitt2011, lower2024')
latest('dragging', 1.001, hypot(0.001, 0.002), NO, 'ciufolini2026, everitt2011')
latest('shadow', -0.08, 0.09, NO, 'eht2022')
latest('orbital_decay', 0.999963, 0.000063, NO, 'kramer2021')
latest('preferred_frame', -0.4, 1.9, NO, 'shaowex2012')
latest('G_dot', -5.0, 9.6, NO, 'biskupek2021')
latest('memory', 0.3, 4.1, NO, 'mitman2026')
latest('wide_binaries', 0.98, 0.05, PART, 'arXiv:2610.28220')
latest('ringing_damping', 1.09, (0.07/AT_90, 0.06/AT_90), NO, 'gwtc5tgr',
       'the mean over the mergers, 1.09 +0.07 -0.06 at 90%, converted to one standard deviation')
latest('ringing_tone', 1.01, 0.02/AT_90, NO, 'gwtc5tgr',
       '1.01 +0.02 -0.02 at 90%, converted to one standard deviation')


# === FURTHER VALUES: THE UNIVERSE =============================================================================
latest('deuterium', 2.508, 0.029, NO, 'pdg2026')
latest('helium', 0.2458, 0.0013, YES, 'lbt2026')
latest('lithium', 1.45, 0.25, YES, 'pdg2026', 'in the oldest stars')
latest('N_eff', 2.82, 0.12, YES, 'spt3g2025')
latest('dipole', 1.73, 0.2345, PART, 'secrest2026, arXiv:2612.35505',
       '1.73(23) and 3.1 standard deviations; the error agrees with both')
latest('rotation', 0.200, 0.073, PART, 'lonappan2026')
latest('Omega_k', -0.0048, 0.0048, YES, 'omori2026', 'the microwave background alone')
latest('r', 0.014, 0.011, YES, 'bicep2021', '0.014 +0.010 -0.011')
latest('running', 0.0060, 0.0055, YES, 'arXiv:2503.14454')
latest('f_NL_local', -0.1, 5.0, YES, 'jung2025')
latest('f_NL_equilateral', 6., 46., YES, 'jung2025')
latest('A_L', 1.037, 0.034, YES, 'omori2026')
latest('H_0', 73.21, 0.72, PART,
       'ldn2025, tdcosmo2026, abac2026, vogl2024, schuldt2026, mortsell2026, pascale2025, pierel2025',
       'the mean of eight independent direct measurements, each by its error on the side of the mean')
latest('Omega_m', 0.310, 0.012, PART, 'camilleri2026')
latest('S_8', 0.792, hypot(0.009, 0.0145), YES, 'des2026', 'one mean of the lensing of galaxies')
latest('forest_power', 0.382, 0.026, YES, 'desi2026lya, arXiv:2412.05372')
latest('forest_slope', -2.313, 0.006, YES, 'desi2026lya, arXiv:2412.05372')
# over the sound horizon: D_V, then (D_M, D_H) and their correlation (desi2025, desiforest2026)
DESI = {'0.295': (7.942, 0.075), '0.510': (13.588, 0.167, 21.863, 0.425, -0.459),
        '0.706': (17.351, 0.177, 19.455, 0.330, -0.404), '0.934': (21.576, 0.152, 17.641, 0.193, -0.416),
        '1.321': (27.601, 0.318, 14.176, 0.221, -0.434), '1.484': (30.512, 0.760, 12.817, 0.516, -0.500),
        '2.330': (39.32, 0.33, 8.600, 0.066, 0.225)}
for z, row in DESI.items():
    source = 'desiforest2026' if z == '2.330' else 'desi2025'
    latest(('D_V_' if len(row) == 2 else 'D_M_') + z, row[0], row[1], PART, source)
    if len(row) > 2:
        latest('D_H_' + z, row[2], row[3], PART, source)


# --- a difference that its source gives in sigma alone: ours less the measured --------------------------------
SIGNIFICANCE = {'streaming': (-2.3, PART, 'bulk2026')}


# === CORRELATIONS, AS PUBLISHED ===============================================================================
# in this order: the line shape of the Z (janot2020, Table B.12); the heavy flavors at LEP and SLD
# (lepewwg2006); the first two rows of the quarks' mixing (pdg2026); the microwave background (planck2018, since
# omori2026 gives none); further values
CORRELATIONS = [('Z_hadrons', 'Z_width', -.3248), ('R_l', 'Z_width', .0037), ('AFB_l', 'Z_width', .0033),
                ('R_l', 'Z_hadrons', .1960), ('AFB_l', 'Z_hadrons', .0069), ('R_l', 'AFB_l', -.0560),
                ('M_Z', 'Z_width', -.0228), ('M_Z', 'Z_hadrons', -.0521), ('M_Z', 'R_l', .0332),
                ('M_Z', 'AFB_l', .0549), ('R_b', 'R_c', -.18), ('R_b', 'AFB_b', -.10), ('R_b', 'AFB_c', .07),
                ('R_b', 'A_b', -.08), ('R_b', 'A_c', .04), ('R_c', 'AFB_b', .04), ('R_c', 'AFB_c', -.06),
                ('R_c', 'A_b', .04), ('R_c', 'A_c', -.06), ('AFB_b', 'AFB_c', .15), ('AFB_b', 'A_b', .06),
                ('AFB_b', 'A_c', .01), ('AFB_c', 'A_b', -.02), ('AFB_c', 'A_c', .04), ('A_b', 'A_c', .11),
                ('V_us', 'V_ud', .05), ('V_cs', 'V_cd', .63), ('omega_b', 'omega_c', -.5259),
                ('omega_b', 'theta_MC', .3882), ('omega_b', 'A_s', .2412), ('omega_b', 'n_s', .3927),
                ('omega_c', 'theta_MC', -.3432), ('omega_c', 'A_s', -.2490), ('omega_c', 'n_s', -.6696),
                ('theta_MC', 'A_s', .1680), ('theta_MC', 'n_s', .3188), ('A_s', 'n_s', .2299),
                ('R_D', 'R_Dst', -.371), ('forest_power', 'forest_slope', .5)]
CORRELATIONS += [('D_M_' + z, 'D_H_' + z, row[4]) for z, row in DESI.items() if len(row) > 2]
# with the latest data, these are added or replace those above
LATEST_CORRELATIONS = [('m_c/m_s', 'm_b/m_s', .4), ('V_cs', 'V_cd', .30)]

# The six values of the neutrinos together: the published six-dimensional table of bari2026, as a parabola about our
# values that is good to 0.05. Its variables are s12, dm21, s13, |Dm^2| = dm31 - dm21/2, s23, and delta/pi.
NEUTRINOS = ('s12', 'dm21', 's13', 'dm31', 's23', 'delta')
NEUTRINO_TABLE = dict(center=(0.309252, 7.546494, 0.022569, 2.47561, 0.488356, 1.469364),
                      unit=(0.0055, 0.076, 0.00055, 0.0135, 0.03, 0.14), value=6.401,
                      gradient=(2.5025, 3.1844, 2.0159, 0.6444, 1.4075, 1.7331),
                      hessian=((2.2135, 0.7539, 0.0278, -0.2789, -0.0015, 0.0),
                               (0.7539, 2.5851, 0.0371, -0.1829, -0.0019, 0.0007),
                               (0.0278, 0.0371, 2.0173, 0.0937, 0.2968, 0.0866),
                               (-0.2789, -0.1829, 0.0937, 2.0027, 0.571, 0.2496),
                               (-0.0015, -0.0019, 0.2968, 0.571, 3.0367, 0.3535),
                               (0.0, 0.0007, 0.0866, 0.2496, 0.3535, -0.3492)))
# delta, and the number of sigma of that table
DELTA_PROFILE = ((258.46, 263.70, 264.49, 264.60, 267.46), (1.420, 1.525, 1.539, 1.542, 1.594))

# the differences of the Standard Model's own fit from the electroweak rows, in sigma (pdg2026, Table 10.5)
STANDARD_FIT = dict(M_W=-.6, W_width=-1.0, W_to_lnu=-.7, angle_colliders=.1, angle_QFB=-.7, A_l_LEP=.2,
                    A_l_SLD=-2.1, Z_width=-.5, Z_hadrons=.3, R_l=-.7, AFB_l=-1.0, R_b=-.6, R_c=0., AFB_b=2.2,
                    AFB_c=.9, A_b=.6, A_c=-.1, A_strange=.4)
