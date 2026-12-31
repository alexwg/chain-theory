"""borrowed: every number and fit that the theory takes from published calculations of others, each with its
uncertainty and its source (the Supplement's Sec. Reproduction). Borrowed numbers stand in no other file. None is
measured.

Kinds:
  'loops'     loops of the Standard Model. They follow from the gauge group and the charges of the networks, and
              others have computed the integrals.
  'lattice'   the strong or the electroweak force, solved on a lattice, as pure ratios.
  'network'   networks of nuclear reactions, for the light elements. They hold rates from the laboratory.
  'model'     what rests on none of these. Its error is of its own size.

HOW MEASURED NUMBERS ARE KEPT OUT (test_no_measured_number.py tests each point):
  1. Units. A lattice expresses its results in MeV by a measured hadron. Each length and mass here is therefore in the
     lattice's own unit, sqrt(8 t0), where t0 is the flow time at which the smoothed field has a fixed strength, or it
     is a ratio of two numbers of one calculation. The measured hadron cancels.
  2. Quark masses. A lattice quotes its result at certain masses of its pion and its kaon. POINTS holds these masses,
     and CARRY and SIGMA the slopes by which we go from there to our own quark masses. They say where a result holds,
     and they are no input.
  3. Fits. Some results are published as functions of masses near the measured ones. The masses in them are the origin
     of the fit's coordinates. We insert our own ratios to v.
  4. The plasma. A fit in two densities is written for a fixed temperature, which cancels.
  5. Results without a published slope are taken as they stand: c_sph, N_eff, the plasma's states, eta_B, eta_tt,
     eta_ut, xi_zero, and the highest loops. They were computed at the measured masses, which lie within 1% of ours.
     We estimate that no such step reaches a tenth of the error of a value that it enters.

The rule for lattice QCD: where a number has more than one result that passes the criteria of FLAG, all of them enter
one mean by their weights, with the scale factor of the Particle Data Group where they disagree. FLAG's averages for
four and for three flavors in the sea are two such results. Of several results of one group, the latest enters.
"""
import math
from collections import namedtuple
from math import hypot, log, pi, sqrt

import numpy as np


Entry = namedtuple('Entry', 'value error kind source what')
TABLE = {}  # name -> Entry; the value of a function is None, and its error is given in words
FACTOR = {}  # name -> 1; another factor changes one entry for a while, as --rests does


def number(name, value, error, kind, source, what):
    """one borrowed number. error: its uncertainty, or words where its source gives none."""
    TABLE[name] = Entry(value, error, kind, source, what)
    FACTOR[name] = 1.0


def function(name, kind, source, what, error='the next order, not known'):
    """one borrowed function, defined below its entry."""
    TABLE[name] = Entry(None, error, kind, source, what)
    FACTOR[name] = 1.0


class _Given:
    """given.name is the borrowed number of that name."""

    def __getattr__(self, name):
        return TABLE[name].value*FACTOR[name]

given = _Given()


def mean_of(*results):
    """(mean, error) of (value, error) pairs, with the error widened where they disagree, by the rule of the Particle
    Data Group."""
    weights = [1/e**2 for _, e in results]
    m = sum(w*x for w, (x, _) in zip(weights, results))/sum(weights)
    scatter = sum(((x - m)/e)**2 for x, e in results)/(len(results) - 1)
    return m, sqrt(max(1.0, scatter)/sum(weights))


# Riemann's zeta
Z3, Z4, Z5, Z6, Z7 = 1.2020569031595942, pi**4/90, 1.0369277551433699, pi**6/945, 1.0083492773819228


# === LATTICE QCD: THE SCALE, THE QUARKS, AND THE HADRONS' SHARE ===============================================
number('lam3_t0', 0.708, 0.015, 'lattice', 'alpha2026', 'sqrt(8 t0) Lambda3, color\'s scale for three flavors')
number('t0_star', 1.0003, 0.0030, 'lattice', 'alpha2026',
       'sqrt(t0/t0*), the ratio of two reference scales of the lattice')
number('mN_t0', 1.9552, 0.0158, 'lattice', 'bali2023', 'the nucleon\'s mass times sqrt(8 t0*)')
number('sigma_ud', *mean_of((60.9/938, 6.5/938), (42.2/938, 2.4/938)), 'lattice', 'flag2024',
       'd ln m_N/d ln m_ud, by the sigma terms 60.9(6.5) and 42.2(2.4) MeV')
number('sigma_s', *mean_of((41.0/938, 8.8/938), (44.9/938, 6.4/938)), 'lattice', 'flag2024',
       'd ln m_N/d ln m_s, by 41.0(8.8) and 44.9(6.4) MeV')
number('fpi_t0', 0.26979, 0.0022, 'lattice', 'etmc2021t0, alpha2025t0',
       'the pion\'s decay constant times sqrt(8 t0), 0.2698(11) and 0.2697(14) on the two sets of lattices '
       'on which the nucleon was computed as well. Three others are lower by 1.2 to 1.9% (arXiv:1303.1670, '
       '1503.02769, 2601.10857), so the error is 0.8%')
# m_s(2 GeV) of flag2024 over that of bazavov2018
_MS = mean_of((93.46/92.47, 0.58/92.47), (92.4/92.47, 1.0/92.47))[0]
_MS_MUD = mean_of((27.227/27.29, 0.081/27.29), (27.42/27.29, 0.12/27.29))[0]  # and m_s/m_ud alike
number('kaon_line', 5.2758/_MS*(1 + 1/27.29)/(1 + 1/(27.29*_MS_MUD)), 0.042, 'lattice', 'bazavov2018, flag2024',
       'M_K^2 8 t0 over (m_s + m_ud)(2 GeV) sqrt(8 t0): the kaon\'s mass in terms of the quarks\'')
number('pion_line', 11.1195*_MS_MUD/_MS, 0.089, 'lattice', 'bazavov2018, flag2024',
       'M_pi^2 8 t0 over m_ud(2 GeV) sqrt(8 t0): the pion\'s mass in terms of the quarks\'')
# the scale at which the lattices quote masses, 2 GeV, in 1/sqrt(8 t0) by the decay constant's unit
TWO_GEV = 4.1347
# (M_pi, M_K) sqrt(8 t0) at which each lattice quotes its results, by the group's own unit:
#   rqcd    bali2023: 134.8 and 494.2 MeV at 0.4098 fm
#   mainz   conigli2026: 134.977 and 495.011 MeV at sqrt8 x 0.1440 fm
#   fpi     flag2024: 135.0 and 494.6 MeV in units of the pion's decay constant
POINTS = dict(rqcd=(0.27995, 1.02634), mainz=(0.27860, 1.02173), fpi=(0.27909, 1.02251))


def quarks_at(point):
    """(m_ud, m_s) at 2 GeV times sqrt(8 t0), at which the lattice quotes its results."""
    pion, kaon = POINTS[point]
    ud = pion**2/given.pion_line
    return ud, kaon**2/given.kaon_line - ud


# (point, slope in the light quarks' mean mass, slope in the strange quark's): d ln X/d ln m, and dX/d ln m for hvp.
# The slopes are good to half of themselves, and the steps are 1 to 2% of a mass.
#   hvp             the cloud of two pions, by its spectral function (arXiv:2406.19194), and the vector meson of the
#                   strange pairs
#   fBs, xi_B       f_Bs/f_B = 1.2109(41) (bazavov2018b) between the two masses, and the chiral logarithm of f_B
#   fK              f_K/f_pi between the two masses
#   B_K             its fall to the chiral limit
#   tau_ud, tau_us  twice the difference of the two rates over the second, since it goes as m_s^2
CARRY = dict(hvp=('mainz', -1.64e-4, -6.2e-5), fBs=('fpi', 0.01, 0.17), xi_B=('fpi', -0.035, 0.17),
             fK=('fpi', 0.02, 0.16), B_K=('fpi', 0.0, 0.15), tau_ud=('fpi', 0.01, 0.0),
             tau_us=('fpi', 0.0, -0.14))
SOFT = (0.345, 1.09)  # the momenta, in nucleon masses, below which the two steps of hvp fade

number('hvp', 846.4e-5, 3.2e-5, 'lattice', 'conigli2026b',
       'Table I: the hadrons\' share of the running of alpha at Q0 = 3 GeV')
number('hvp_mean', -2.1e-5, 2.7e-5, 'lattice', 'borsanyi2021',
       'Table 20: the change of the mean by a second calculation. At 10 GeV^2 it has 865.0(4.9)e-5 against '
       '871.7(3.3)e-5')
number('hvp_slope', 1.4e-5/(0.0007/0.1440) + 2*(1.64e-4 + 6.2e-5), 'not given there', 'lattice', 'conigli2026b',
       'Table I: its error from the scale, 0.1440(7) fm, as a slope in ln sqrt(t0), less the steps of the '
       'pion and the kaon')
number('hvp_Q0', 6.1922, 'exact: a momentum', 'lattice', 'conigli2026b', 'Q0 sqrt(8 t0) at that scale')
number('hvp_high', 0.019304, 3.5e-5, 'loops', 'conigli2026',
       'Table 7: the running from -Q0^2 to -M_Z^2, at the inputs in HVP_POINT')
number('hvp_timelike', 4.5e-5, 0.2e-5, 'loops', 'conigli2026',
       'the running of alpha from -M_Z^2 to +M_Z^2')
# Q0/M_Z, alpha_s, m_c(Q0)/Q0, and m_b/M_Z of hvp_high
HVP_POINT = dict(split=3/91.1876, alpha_s=0.1183, mc=0.991/3, mb=4.171/91.1876)
function('hvp_form', 'lattice', 'conigli2026',
         'the subtracted polarization to 12 GeV^2, a ratio of polynomials in x = (Q/GeV)^2, and above, with '
         'the slope at its end', 'that of hvp')
HVP_GEV, HVP_END = 2.06404, 12.0  # 1 GeV in 1/sqrt(8 t0) by the same work's sqrt(t0), and the end of the fit


def hvp_form(Q):
    """the hadrons' polarization at -Q^2 over 4 pi alpha, Q in 1/sqrt(8 t0)."""

    def inside(x):
        return (0.102226*x + 0.040299*x*x)/(1 + 2.074048*x + 0.342168*x*x - 0.002788*x**3)
    x = (Q/HVP_GEV)**2
    if x <= HVP_END:
        return FACTOR['hvp_form']*inside(x)
    slope = (inside(HVP_END) - inside(HVP_END*(1 - 1e-5)))/1e-5
    return FACTOR['hvp_form']*(inside(HVP_END) + slope*log(x/HVP_END))

number('tau_ud', 3.650, 0.028, 'lattice', 'etmc2023',
       'the tau\'s rate to u and d over |V_ud|^2, at TAU_POINT')
number('tau_us', 3.407, 0.022, 'lattice', 'etmc2024', 'the tau\'s rate to u and s over |V_us|^2, at TAU_POINT')
TAU_POINT = 13.626*0.26979  # m_tau sqrt(8 t0) of that lattice, by its decay constant


# === THE PLASMA ===============================================================================================
number('scattering_next', 1.0, 0.03, 'loops', 'bodeker2019',
       'the next order of the scattering by the neutrinos\' mass term, not known: none is included, and the error is '
       'our estimate')
number('winding_weak', 9.9, 0.8, 'lattice', 'moore2011, annala2023, bodeker2000',
       'the windings of the weak field: the coefficient of a formula with one logarithm. The mean of three '
       'simulations, which give 10.0(3), 9.1(5), and 11.1(9); the error is mostly that of the logarithm')
number('winding_strong', 132., 13.2, 'lattice', 'moore2011', 'the windings of the strong field: the coefficient')
function('winding_gluons', 'loops', 'bodeker2025',
         'Eqs. (4.14) and (5.1): what the gluons add to the rate of the weak windings, 2% near 3e12 GeV',
         'within that of winding_weak')


def _winding_rate(N, flavors, higgs, g2, coefficient):
    """the diffusion of a field's windings over T^4 by the fit, for the static magnetic coupling g2."""
    alpha, mass = g2/(4*pi), sqrt(g2*(2*N + flavors + higgs)/6)
    x = 4.0
    for _ in range(60):
        x = log(mass/(N*alpha*x)) + 3.041
    return coefficient*g2/mass**2*x*alpha**5


def _static(N, g2, m):
    """the coupling of the static magnetic fields over T, from the MS-bar coupling at pi T: the other modes at one
    loop (arXiv:hep-ph/9508379), then the electric field and, for the weak field, the Higgs quanta of mass m T."""
    Lb = 2*(log(1/4) + 0.5772157)
    Lf, k = Lb + 4*log(2), 1/(16*pi**2)
    if N == 2:
        x = g2*(1 + g2*k*(43/6*Lb - 4*Lf + 2/3))
        return x*(1 - 2*x/(48*pi*sqrt(11/6*x)) - x/(48*pi*m))
    x = g2*(1 + g2*k*(11*Lb - 4*Lf + 1))
    return x*(1 - 3*x/(48*pi*sqrt(2*x)))


def _with_gluons(g2, g3):
    """the rate of the weak windings over that without gluons. The windings are slowed by the currents of the
    weak charges, and gluons scatter the quarks, which then carry less current."""
    mass2, x = 11/6*g2, 2.0
    for _ in range(60):
        x = log(2*pi*sqrt(mass2)/(g2*x))
    weak, strong = g2/(2*pi)*(x + 3.041), g3/(3*pi)*2*g3*log(3/sqrt(2*g3))  # how often each force scatters them
    kept = 0.9767*weak/(weak + 0.2107*strong)  # the quarks' current over that without gluons
    quarks = (9/12)/(11/6)  # their share of the current
    return 1/(1 - FACTOR['winding_gluons']*(1 - kept)*quarks)


def winding_rates(g2, g3, m):
    """the diffusion of the weak and of the strong field's windings over T^4, at the temperature T where the MS-bar
    couplings squared at pi T are g2 and g3 and the mass of the Higgs quanta is m T."""
    return (_winding_rate(2, 6, 1, _static(2, g2, m), given.winding_weak)*_with_gluons(g2, g3),
            _winding_rate(3, 6, 0, _static(3, g3, m), given.winding_strong))

function('handedness_rates', 'loops', 'bodeker2019',
         'the rates at which quarks and leptons change their handedness with a Higgs quantum, at leading order with '
         'the soft exchanges summed; for quarks the same formula with color', '7% for leptons, 12% for quarks')


def handedness_rates(gY, g2, g3, yt):
    """(down quark, up quark, lepton): the rate over y^2 T^4."""
    def soft(C):
        return C*(2.69 + 2.03 + log(1/(4*C)))

    def rate(C_left, C_right, colors):
        return FACTOR['handedness_rates']*colors/(512*pi)*(yt*(2.82 + 1.48)/4 + soft(C_left) + soft(C_right)
                + C_higgs*(3.52 - 2.69 + 0.776 - 2.03))
    C_higgs = 3/4*g2 + gY/4  # also that of a lepton doublet
    quark = 4/3*g3 + 3/4*g2 + gY/36
    return (rate(quark, 4/3*g3 + gY/9, 3), rate(quark, 4/3*g3 + 4/9*gY, 3), rate(C_higgs, gY, 1))

function('capacities', 'loops', 'bodeker2014, bodeker2015',
         'Eqs. (56) and (59) of the first, and for the Higgs quanta Eqs. (6.6) and (6.7) of the second: the change '
         'by the couplings of the charge that a field holds at a given potential',
         '1% for the Higgs quanta, 0.7% for quarks')


def capacities(gY, g2, g3, yt, quartic, m):
    """(the factors of Q1..3, u1..3, d1..3, e1..3, and the Higgs quanta, and that of the lepton doublets)."""
    k, n = 3/(8*pi**2), FACTOR['capacities']
    Q, u = 1 - n*k*(gY/36 + 3/4*g2 + 4/3*g3), 1 - n*k*(4/9*gY + 4/3*g3)
    d, e, doublet = 1 - n*k*(gY/9 + 4/3*g3), 1 - n*k*gY, 1 - n*k*(gY/4 + 3/4*g2)
    # the slow Higgs quanta in the slow gauge fields, whose electric parts have the masses e T
    slow = sum(w*(e/m - 1 - 4*log(2*m/(2*m + e))) for w, e in ((gY, sqrt(11/6*gY)), (3*g2, sqrt(11/6*g2))))
    higgs = 1 + n*(-3/2*m/pi + 3/(4*pi**2)*(2*quartic + (gY + 3*g2)/8 + slow/16) + 3*yt/(16*pi**2))
    out = np.array([Q]*3 + [u]*3 + [d]*3 + [e]*3 + [higgs])
    out[2] -= n*3*yt/(16*pi**2)
    out[5] -= n*3*yt/(8*pi**2)
    return out, doublet

number('c_sph', 0.3328, 0.0005, 'lattice', 'benso2026',
       'baryons per unit of B - L through the crossover, a function of m_H/v')
number('g_energy', 105.17, 0.10, 'loops', 'saikawa2018',
       'the states g* of the plasma, by its energy, near 1e15 GeV, interactions included')
number('g_entropy', 105.17, 0.10, 'loops', 'saikawa2018',
       'the states g* of the plasma, by its entropy, near 1e15 GeV')
number('g_today', 3.930, 0.001, 'loops', 'bennett2021', 'the states g* today, by the entropy')
number('N_eff', 3.044, 0.0002, 'loops', 'bennett2021',
       'the neutrinos\' share of the radiation, in units of one that decouples at once')


# === LATTICE QCD: THE B MESONS AND THE KAONS ==================================================================
number('fBs_fpi', *mean_of((230.3/130.5, 1.3/130.5), (228.4/130.5, 3.7/130.5)), 'lattice', 'flag2024',
       'f_Bs over f_pi, 230.3(1.3) and 228.4(3.7) MeV over the decay constant that sets those MeV')
number('fBsB_fpi', *mean_of((256.1/130.5, 5.7/130.5), (274/130.5, 8/130.5)), 'lattice', 'flag2024',
       'f_Bs sqrt(B) over f_pi, by 256.1(5.7) and 274(8) MeV in the same way')
number('xi_B', *mean_of((1.216, 0.016), (1.206, 0.017)), 'lattice', 'flag2024',
       'the ratio of f sqrt(B) for the B_s and the B_d')
number('fK_fpi', *mean_of((1.1934, 0.0019), (1.1916, 0.0034)), 'lattice', 'flag2024', 'f_K over f_pi')
number('B_K', 0.7627, 0.0060, 'lattice', 'gorbahn2025',
       'the bag parameter of the kaons for three flavors, the mean of all lattices')
number('ew_tt', -0.010, 0.004, 'loops', 'brod2021', 'the electroweak loops on eta_tt')
number('ew_ut', 0.005, 'not given there', 'loops', 'brod2022', 'the electroweak loops on eta_ut')
number('dim_eight', 0.010, 0.003, 'lattice', 'ciuchini2022',
       'operators of dimension eight in the mixing of the kaons')
_MB = mean_of((4.195, 0.014), (4.26, 0.10))[0]  # m_b(m_b) of flag2024 with bazavov2018's, in GeV
number('Bs_line', 5.36693/_MB, 0.0043, 'lattice', 'flag2024', 'the mass of the B_s over m_b(m_b) at MB_POINT')
number('Bd_line', 5.27972/_MB, 0.0043, 'lattice', 'flag2024', 'the mass of the B over m_b(m_b) at MB_POINT')
# m_b(m_b) sqrt(8 t0) there; dM/dm_b; the power of the meson's mass in f_B
MB_POINT, MB_SLOPE, FB_POWER = _MB/0.1305*0.26979, 1.15, -0.30
number('eta_B', 0.5510, 'not given there', 'loops', 'pdg2026', 'QCD on the mixing of the B, with m_t(m_t)')
number('eta_tt', 0.55, 0.023, 'loops', 'brod2020', 'Eq. (16): QCD on the mixing of the kaons by the top quark')
number('eta_ut', 0.402, 0.005, 'loops', 'brod2020', 'QCD on the mixing of the kaons by the charm quark')
number('eps_long', 0.5, 0.3, 'model', 'buras2010',
       'Eq. (33): one less the share of the long-distance part, by two pions, in Delta m_K, a share '
       'between none and all')
number('xi_zero', -2.33e-4, 0.74e-4, 'lattice', 'rbc2020', 'Im A_0/Re A_0 of the kaons\' decay, at EPS_TAU')
EPS_TAU = -0.000663  # Im tau = -Im(V_ts* V_td/V_us* V_ud) of that calculation, its Table XI


def neutral_kaon(ratio, ud, st, down):
    """f_K0 over the f_K+ of FLAG's averages: flag2024, Eqs. (74) and (75), at our own quark masses, to first order in
    m_d - m_u."""
    f0, pion2, kaon2 = given.fpi_t0, given.pion_line*ud, given.kaon_line*(ud + st)
    R = (st - ud)/(2*(down - ud))
    loop = 2/(3*(4*pi*f0)**2)*(kaon2 - pion2 - pion2*log(kaon2/pion2))
    return 1 - 3/(4*R)*(-4/3*(ratio - 1) + loop)

number('muon_pair', 0.4690, 0.0035, 'loops', 'bobeth2014',
       'Eq. (4): the amplitude of B_s -> mu mu at MUON_PAIR_POINT')
number('muon_pair_qed', 0.995, 0.005, 'loops', 'czaja2024', 'the photons of its last state')
MUON_PAIR_POINT = dict(Mt=173.1/246.2196, alpha_s=0.1184, powers=(1.53, -0.09))


# === QCD BEYOND THREE LOOPS, AND THE DECOUPLING BEYOND TWO ====================================================
function('beta_45', 'loops', 'baikov2017, vanritbergen1997', 'the running of alpha_s at four and five loops')


def beta_45(nf):
    b3 = (149753/6 + 3564*Z3 - (1078361/162 + 6508*Z3/27)*nf + (50065/162 + 6472*Z3/81)*nf**2
          + 1093*nf**3/729)/256
    b4 = (8157455/16 + 621885/2*Z3 - 88209/2*Z4 - 288090*Z5
          + nf*(-336460813/1944 - 4811164/81*Z3 + 33935/6*Z4 + 1358995/27*Z5)
          + nf**2*(25960913/1944 + 698531/81*Z3 - 10526/9*Z4 - 381760/81*Z5)
          + nf**3*(-630559/5832 - 48722/243*Z3 + 1618/27*Z4 + 460/9*Z5) + nf**4*(1205/2916 - 152/81*Z3))/1024
    return FACTOR['beta_45']*b3, FACTOR['beta_45']*b4

function('gamma_45', 'loops', 'baikov2014, chetyrkin1997',
         'the running of a quark\'s mass at four and five loops')


def gamma_45(nf):
    g3 = (4603055/162 + 135680/27*Z3 - 8800*Z5 + (-91723/27 - 34192/9*Z3 + 880*Z4 + 18400/9*Z5)*nf
          + (5242/243 + 800/9*Z3 - 160/3*Z4)*nf**2 + (-332/243 + 64/27*Z3)*nf**3)/256
    g4 = (99512327/162 + 46402466/243*Z3 + 96800*Z3**2 - 698126/9*Z4 - 231757160/243*Z5 + 242000*Z6 + 412720*Z7
          + nf*(-150736283/1458 - 12538016/81*Z3 - 75680/9*Z3**2 + 2038742/27*Z4
                + 49876180/243*Z5 - 638000/9*Z6 - 1820000/27*Z7)
          + nf**2*(1320742/729 + 2010824/243*Z3 + 46400/27*Z3**2 - 166300/27*Z4 - 264040/81*Z5 + 92000/27*Z6)
          + nf**3*(91865/1458 + 12848/81*Z3 + 448/9*Z4 - 5120/27*Z5)
          + nf**4*(-260/243 - 320/243*Z3 + 64/27*Z4))/1024
    return FACTOR['gamma_45']*g3, FACTOR['gamma_45']*g4

function('step_a_34', 'loops', 'schroder2006, chetyrkin1998',
         'the decoupling of a heavy quark from alpha_s at three and four loops')


def step_a_34(nl):
    return (FACTOR['step_a_34']*(564731/124416 - 82043/27648*Z3 - 2633/31104*nl),
            FACTOR['step_a_34']*(5.170347 - 1.009932*nl - 0.0219784*nl**2))

function('step_m_34', 'loops', 'liu2015',
         'the decoupling of a heavy quark from the masses of the lighter ones at three and four loops')


def step_m_34(nl):
    return FACTOR['step_m_34']*(1.8476 + 0.0247296*nl), FACTOR['step_m_34']*(6.850 - 1.466*nl + 0.05616*nl**2)

function('pole_234', 'loops', 'marquard2016',
         'a quark\'s pole over its running mass at two to four loops, five light flavors', '0.04% of the pole')


def pole_234():
    return [FACTOR['pole_234']*x for x in (13.4434 - 1.0414*5, 190.595 - 26.655*5 + 0.6527*25,
                                           3567.602 - 745.721*5 + 43.396*25 - 0.678141*125)]

number('pole_light', 1.6514e-4, 'the fourth loop, not known', 'loops', 'beneke2017',
       'Sec. 5: the masses of the bottom and the charm quark in the loops of the top\'s pole')
function('adler_234', 'loops', 'baikov2008', 'the non-singlet terms of the Adler function at two to four loops')


def adler_234(nf):
    return [FACTOR['adler_234']*x for x in (1.9857 - 0.1153*nf, 18.2427 - 4.2158*nf + 0.0862*nf**2,
                                            {3: 49.076, 4: 27.389, 5: 9.210}[nf])]

function('tau_series', 'loops', 'baikov2008',
         'the tau\'s hadronic series; only the difference of two of its values enters')


def tau_series(a):
    return FACTOR['tau_series']*1.0201*(1 + a + 5.2023*a**2 + 26.366*a**3 + 127.08*a**4)


# === ELECTROWEAK LOOPS ========================================================================================
number('leptons_three', 1.1e-6, 'not given there', 'loops', 'steinhauser1998',
       'the leptons\' share of the running of alpha at three loops, at M_Z')
function('alpha_qcd', 'loops', 'fanchiotti1993, baikov2012',
         'QCD\'s terms from the on-shell alpha to that of MS-bar at M_Z')
ALPHA_QCD_3 = -42.999  # the third order, baikov2012, Eqs. (3.2) to (3.5)


def alpha_qcd(a):
    return (FACTOR['alpha_qcd']*(a*(605/108 - 44/9*Z3)
                                 + a*a*(976481/23328 - 253/36*pi**2/6 - 781/18*Z3 + 275/27*Z5)
                                 + ALPHA_QCD_3*a**3))

number('alpha_two', -0.0091, 0.001, 'loops', 'martin2019',
       'Eq. (1.11): the two-loop electroweak terms in the matching of 1/alpha')
number('angle_two', 3.05e-5, '2.5e-5, the size of the last loop of QCD', 'loops', 'martin2025',
       'Eqs. (3.16) to (3.18): the two-loop electroweak terms in the matching of the weak angle at the top')
V_PUBLISHED = 246.2196  # v in the unit of all fits below. Our own v sets this unit, so it cancels
function('w_mass', 'loops', 'awramik2004',
         'Eqs. (6), (7), and (9) of version 3: the mass of the W, with QCD\'s fourth loop', '4 MeV')
number('w_third', 4.37e-3, 'not given there', 'loops', 'dubovyk2026, chen2020w',
       'the third order with closed loops of fermions, in GeV of the fit')


def w_mass(MH, mt, dal, als, MZ):
    dH, dh, dt = log(MH/100), (MH/100)**2, (mt/174.3)**2 - 1
    return (FACTOR['w_mass']*(80.3779 - 0.05263*dH - 0.010239*dH**2 + 0.000954*dH**4 - 0.000054*(dh - 1)
                              - 1.077*(dal/0.05907 - 1) + 0.5252*dt - 0.0700*dt**2 - 0.004102*dH*dt
                              + 0.000111*dh*dt - 0.0774*(als/0.119 - 1) + 115.0*(MZ/91.1875 - 1))
                              + given.w_third)

number('eff_less_msbar', 0.00032, 'not given there', 'loops', 'pdg2026',
       'the effective angle less that of MS-bar at M_Z')
REF_ALPHA = 0.1181  # the strong coupling about which the vev's slope is written
REF_QUARTIC = 172.4, 125.20  # the masses of the top and the Higgs boson at which lambda is given, in that unit
REF_TOP, REF_HIGGS = 173.1, 125.1  # those at which y_t is given
function('top_yukawa', 'loops', 'martin2019, buttazzo2013',
         'the top\'s Yukawa coupling from its pole: Eq. (1.11), with slopes')
TOP_FOURTH = 0.0000215  # the fourth loop of QCD in the slope in alpha_s; the source has three


def top_yukawa(Mt, Mh, als):
    return (FACTOR['top_yukawa']*0.93480082 + 0.00556*(Mt - REF_TOP) - 0.00003*(Mh - REF_HIGGS)
            - (0.00042 + TOP_FOURTH)*(als - 0.1181)/0.0007)

function('higgs_quartic', 'loops', 'martin2025, buttazzo2013',
         'the self-coupling of the Higgs boson from its mass: Eq. (3.24), with slopes and the tree term exact')


def higgs_quartic(Mt, Mh):
    tree = lambda m: m*m/(2*V_PUBLISHED**2)
    # martin2025, Eq. (3.24); martin2019 has 0.12603842 at 173.1 and 125.1, which is 2.4e-5 lower when carried here
    return (FACTOR['higgs_quartic']*0.12629692 + tree(Mh) - tree(REF_QUARTIC[1])
            + (0.00206 - REF_QUARTIC[1]/V_PUBLISHED**2)*(Mh - REF_QUARTIC[1]) - 0.00004*(Mt - REF_QUARTIC[0]))

number('landau_vev', 246.59709/V_PUBLISHED, 8.8e-6, 'loops', 'martin2025',
       'Eqs. (3.22) to (3.25): the MS-bar vev in Landau gauge over the vev of G_F, at the point of y_t, '
       'three loops')
number('landau_slope', 0.78, 'not given there', 'loops', 'martin2025',
       'Eq. (4.1): its slope in the top, over that of the one-loop form')
number('cloud_two', 2.0e-6, 2.3e-6, 'loops', 'martin2019b', 'the electron\'s weak cloud at two loops, at m_H')
number('weak_two_top', 4.75e-4, 'not estimated', 'loops', 'martin2019, martin2025, martin2019b',
       'the second order of the top\'s weak cloud at m_H, less the electron\'s')
number('weak_two_bottom', -1.75e-4, 'not estimated', 'loops', 'bednyakov2017',
       'Eq. (38): the second order of the bottom quark\'s weak cloud, carried to m_H, less the electron\'s')
function('sm_yukawa_two', 'loops', 'buttazzo2013', 'Appendix A: the Yukawa couplings and lambda at two loops')


def sm_yukawa_two(y):
    g1, g2, g3, yt, yb, ya, l = y
    k = FACTOR['sm_yukawa_two']
    dt = (yt*(-12*yt - 11*yb/4 - 9*ya/4 - 12*l + 36*g3 + 225*g2/16 + 393*g1/80)
          + yb*(-yb/4 + 5*ya/4 + 4*g3 + 99*g2/16 + 7*g1/80) + ya*(-9*ya/4 + 15*g2/8 + 15*g1/8) + 6*l**2
          - 108*g3**2 - 23*g2**2/4 + 1187*g1**2/600 + 9*g3*g2 + 19*g3*g1/15 - 9*g2*g1/20)
    db = (yt*(-yt/4 - 11*yb/4 + 5*ya/4 + 4*g3 + 99*g2/16 + 91*g1/80)
          + yb*(-12*yb - 9*ya/4 - 12*l + 36*g3 + 225*g2/16 + 237*g1/80) + 6*l**2 - 108*g3**2 - 23*g2**2/4
          - 127*g1**2/600 + 9*g3*g2 + 31*g3*g1/15 - 27*g2*g1/20)
    da = yt*(-27*yt/4 + 20*g3 + 45*g2/8 + 17*g1/8) - 23*g2**2/4 + 1371*g1**2/200
    dl = (l**2*(-156*l - 72*yt - 72*yb - 24*ya + 54*g2 + 54*g1/5)
          + l*yt*(-3*yt/2 - 21*yb + 40*g3 + 45*g2/4 + 17*g1/4) + l*yb*(-3*yb/2 + 40*g3 + 45*g2/4 + 5*g1/4)
          + l*ya*(-ya/2 + 15*g2/4 + 15*g1/4) + l*(-73*g2**2/16 + 1887*g1**2/400 + 117*g2*g1/40)
          + yt**2*(15*yt - 3*yb - 16*g3 - 4*g1/5) + yt*(-9*g2**2/8 - 171*g1**2/200 + 63*g2*g1/20)
          + yb**2*(15*yb - 3*yt - 16*g3 + 2*g1/5) + yb*(-9*g2**2/8 + 9*g1**2/40 + 27*g2*g1/20)
          + ya**2*(5*ya - 6*g1/5) + ya*(-3*g2**2/8 - 9*g1**2/8 + 33*g2*g1/20) + 305*g2**3/32 - 3411*g1**3/4000
          - 289*g2**2*g1/160 - 1677*g2*g1**2/800)
    return k*dt, k*db, k*da, k*dl

function('sm_three', 'loops', 'buttazzo2013, mihaila2012, chetyrkin2012',
         'Appendix A: all couplings at three loops, with QCD\'s fourth')


def sm_three(y):
    g1, g2, g3, yt, yb, ya, l = y
    k = FACTOR['sm_three']
    d1 = (yt*(189*yt/16 - 29*g3/5 - 471*g2/32 - 2827*g1/800) + l*(-9*l/5 + 9*g2/10 + 27*g1/50) + 297*g3**2/5
          + 789*g2**2/64 - 388613*g1**2/24000 - 3*g3*g2/5 - 137*g3*g1/75 + 123*g2*g1/160)
    d2 = (yt*(147*yt/16 - 7*g3 - 729*g2/32 - 593*g1/160) + l*(-3*l + 3*g2/2 + 3*g1/10) + 81*g3**2
          + 324953*g2**2/1728 - 5597*g1**2/1600 + 39*g3*g2 - g3*g1/5 + 873*g2*g1/160)
    d3 = (yt*(15*yt - 40*g3 - 93*g2/8 - 101*g1/40) + 65*g3**2/2 + 109*g2**2/8 - 523*g1**2/120 + 21*g3*g2
          + 77*g3*g1/15 - 3*g2*g1/40 - 2472.28*g3**3/(16*pi**2))
    dt = (yt**2*(58.6028*yt + 198*l - 157*g3 - 1593*g2/16 - 2437*g1/80)
          + yt*(l*(15*l/4 + 16*g3 - 135*g2/2 - 127*g1/10) + 363.764*g3**2 + 16.990*g2**2 - 24.422*g1**2
                + 48.370*g3*g2 + 18.074*g3*g1 + 34.829*g2*g1) + l*l*(45*g2 + 9*g1 - 36*l)
                + l*(-171*g2**2/16 - 1089*g1**2/400 + 117*g2*g1/40) - 619.35*g3**3 + 169.829*g2**3
                + 16.099*g1**3 + 73.654*g3**2*g2 - 15.096*g3**2*g1 - 21.072*g3*g2**2 - 22.319*g3*g1**2
                - 321*g3*g2*g1/20 - 4.743*g2**2*g1 - 4.442*g2*g1**2)
    dl = (l**3*(6011.35*l + 873*yt - 387.452*g2 - 77.490*g1)
          + l**2*yt*(1768.26*yt + 160.77*g3 - 359.539*g2 - 63.869*g1)
          + l**2*(-790.28*g2**2 - 185.532*g1**2 - 316.64*g2*g1)
          + l*yt**2*(-223.382*yt - 662.866*g3 - 5.470*g2 - 21.015*g1)
          + l*yt*(356.968*g3**2 - 319.664*g2**2 - 74.8599*g1**2 + 15.1443*g3*g2 + 17.454*g3*g1 + 5.615*g2*g1)
          + l*g2**2*(-57.144*g3 + 865.483*g2 + 79.638*g1) + l*g1**2*(-8.381*g3 + 61.753*g2 + 28.168*g1)
          + yt**3*(-243.149*yt + 250.494*g3 + 74.138*g2 + 33.930*g1)
          + yt**2*(-50.201*g3**2 + 15.884*g2**2 + 15.948*g1**2 + 13.349*g3*g2 + 17.570*g3*g1 - 70.356*g2*g1)
          + yt*g3*(16.464*g2**2 + 1.016*g1**2 + 11.386*g2*g1) + yt*g2**2*(62.500*g2 + 13.041*g1)
          + yt*g1**2*(10.627*g2 + 11.117*g1) + g3*(7.536*g2**3 + 0.663*g1**3 + 1.507*g2**2*g1 + 1.105*g2*g1**2)
          - 114.091*g2**4 - 1.508*g1**4 - 37.889*g2**3*g1 + 6.500*g2**2*g1**2 - 1.543*g2*g1**3)
    return k*d1, k*d2, k*d3, k*dt, k*dl

function('four_loops', 'loops', 'chetyrkinzoller2016, baikov2014, davies2020',
         'the leading fourth loops: g3^6 y_t^4 in lambda, QCD alone in y_t, and the published size of those '
         'of g1, g2, and g3')
# of g1, g2, g3 at the top's pole, where they are 8%, 5%, and 127% of the third, less QCD's own part
FOURTH = 8.29, 9.49, -5.54


def gauge_four(y):
    """the fourth loop of the gauge couplings, to be added to those of sm_three: by its published size at the top, 8%,
    5%, and 127% of the third (davies2020), less the part of QCD alone, which sm_three has."""
    g1, g2, g3, yt, yb, ya, l = y
    a = (g3/1.35)**3
    return FOURTH[0]*a, FOURTH[1]*a, FOURTH[2]*a


def quartic_four(y):
    return FACTOR['four_loops']*8308.17/2*y[2]**3*y[3]**2


def yukawa_four(y):
    return -2*FACTOR['four_loops']*gamma_45(6)[0]*256*y[2]**4

function('higgs_field_23', 'loops', 'chetyrkin2012',
         'the anomalous dimension of the Higgs field in Landau gauge at two loops, and at three without '
         'electroweak couplings')


def higgs_field_23(y):
    g1, g2, g3, yt, yb, ya, l = y
    gY = 0.6*g1
    k = FACTOR['higgs_field_23']
    return (k*(6*l*l + 20*g3*yt - 27/4*yt*yt + (45/8*g2 + 85/24*gY)*yt - 271/32*g2*g2 + 9/16*g2*gY
               + 431/96*gY*gY), k*((910/3 - 96 - 24*Z3)*g3*g3*yt + (15/2 - 72*Z3)*g3*yt*yt
                                   + (789/16 + 9*Z3)*yt**3 - 36*l**3 - 135/2*l*l*yt + 45*l*yt*yt))

function('weinberg_23', 'loops', 'ibarra2025, chetyrkin2012',
         'Eq. (21): the running of the neutrinos\' operator at two loops, and the term g3^4 y_t^2 at three')


def weinberg_23(y):
    g1, g2, g3, yt, yb, ya, l = y
    gY = 0.6*g1
    T = 3*yt + 3*yb + ya
    k = FACTOR['weinberg_23']
    two = -(129/8*gY**2 + 83/4*gY*g2 + 169/24*g2**2 + 4*l*(gY + 7*l + 2*T) - 15/4*g2*T - 40*g3*(yt + yb)
            - 5/12*gY*(15*ya + 17*yt + 5*yb) + 0.5*(3*yt**2 + 3*yb**2 + ya**2) - 3*yt*yb)
    return k*two, k*2*(910/3 - 96 - 24*Z3)*g3**2*yt


# --- the pole of the Z and the vev of G_F from the couplings at one scale: one loop in full, the rest by martin2025
number('z_beyond', -22.505e-3, 2.0e-3, 'loops', 'martin2025',
       'Eqs. (3.16) to (3.24): two loops and the third of QCD, on M_Z')
number('vev_beyond', -5.25e-5, 0.88e-5, 'loops', 'martin2025',
       'sqrt2 G_F v^2 - 1 beyond one loop and the two-loop QCD term, to three loops')
number('z_three', -0.34e-3, 'within that of z_beyond', 'loops', 'martin2025, faisst2003',
       'the leading terms of the third loop, g3^2 y_t^4 and y_t^6, on M_Z')
Q_POLE, BEYOND_YT = 160.0, 0.934995  # the scale, in the unit of the fits, and the top's coupling there


def _loop_a(x, q):
    """the one-loop integral with one line, x = m^2, q = the scale squared."""
    return x*(log(x/q) - 1)


def _loop_b(x, y, s, q):
    """the one-loop integral with two lines of masses squared x and y at the momentum squared s."""
    if x == y == 0:
        return complex(2 - log(s/q), pi)
    if x == 0 or y == 0:
        m = max(x, y)
        return 2 - log(m/q) + (m - s)/s*np.log(complex(1 - s/m, -1e-300))
    b = x - y - s
    d = np.sqrt(complex(b*b - 4*s*y))
    f = lambda r: (1 - r)*np.log(1 - r) + r*np.log(-r) - 1
    return -(log(s/q) + f((-b + d)/(2*s) + 1e-14j) + f((-b - d)/(2*s) - 1e-14j))


def _masses_squared(y, v):
    """(g_Y^2, g2^2, g_Z^2, y_t^2) and the W, Z, Higgs boson, and top, squared, from the couplings y and the
    vev."""
    gY, g2, yt2 = 0.6*y[0], y[1], y[3]
    gz2 = g2 + gY
    return (gY, g2, gz2, yt2), (g2*v*v/4, gz2*v*v/4, 2*y[6]*v*v, yt2*v*v/2)


def z_mass(y, v):
    """M_Z with a running width, as the experiments quote it, from the couplings y and the MS-bar vev at Q_POLE. The
    one loop is arXiv:1505.04833, Eq. (2.22)."""
    (gY, g2, gz2, yt2), (W, Z, h, t) = _masses_squared(y, v)
    q, k = Q_POLE**2, 1/(16*pi**2)
    A, B = (lambda x: _loop_a(x, q)), (lambda a, b, s: _loop_b(a, b, s, q))
    c2 = lambda T, Q: gz2*(T - Q*gY/gz2)**2
    up_left, up_right = c2(.5, 2/3), c2(0, 2/3)
    down, leptons = c2(-.5, -1/3) + c2(0, -1/3), c2(-.5, -1) + c2(0, -1) + c2(.5, 0)
    light = -2/3*Z*B(0, 0, Z) + 2/9*Z
    top = 2/3*(t - Z)*B(t, t, Z) - 4/3*A(t) + 2/9*Z - 4/3*t
    left_times_right = gz2*(.5 - 2/3*gY/gz2)*(-2/3*gY/gz2)
    fermions = (3*(up_left + up_right)*top - 12*left_times_right*t*B(t, t, Z)
                + (6*(up_left + up_right) + 9*down + 3*leptons)*light)
    bosons = ((4*W - Z)*(W/Z + 5/3 + Z/(12*W))*B(W, W, Z) + (4*W/Z - 4/3 - Z/(6*W))*A(W)
              + (4*h*Z - 12*Z*Z - h*h)/(12*W)*B(h, Z, Z) + (h - 2*Z)/(12*W)*A(Z) + (3*Z - h)/(12*W)*A(h)
              + 4*W*W/Z - 4*W/3 + 5*Z/9 + h*Z/(6*W) + Z*Z/(18*W))
    pole = complex(Z + k*(fermions + g2*bosons))
    return (sqrt(pole.real + pole.imag**2/pole.real) + given.z_beyond + 0.030*log(sqrt(yt2)/BEYOND_YT)
            + given.z_three)


def vev_of_fermi(y, v):
    """(sqrt2 G_F)^(-1/2) from the couplings y and the MS-bar vev at Q_POLE: one loop and the two-loop QCD
    term, martin2019, Eqs. (4.3) and (4.8)."""
    (gY, g2, gz2, yt2), (W, Z, h, t) = _masses_squared(y, v)
    k, g3, quartic = 1/(16*pi**2), y[2], y[6]
    A = lambda x: _loop_a(x, Q_POLE**2)
    r = A(t)/t
    one = (.75*(g2 - gY)*(A(Z) - A(W))/(Z - W) + .75*((4*g2 - 24*quartic)*A(W) - g2*A(h))/(h - W) + 3*yt2*r
           - (3*g2 + gY)/8 + 1.5*yt2 - quartic)
    two = g3*yt2*(8*pi**2/6 - 17 - 16*r - 12*r*r)
    # 10.8 MeV per GeV of the top, martin2025, Eq. (4.1), at three loops
    slope = 1.15e-3*log(sqrt(yt2)/BEYOND_YT)
    return v/sqrt(1 + k*one + k*k*two + given.vev_beyond + slope)


# === WIDTHS ===================================================================================================
function('z_pole', 'loops', 'dubovyk2019, freitas2014',
         'Eq. (2.9) and Table 1: the Z\'s width, ratios, and cross section at two loops',
         '0.4 MeV, 6 pb, 0.006, 5e-5, 1e-4')
number('z_third', 0.484, 'not given there', 'loops', 'chen2020w, chen2020z',
       'closed loops of fermions at third order in the Z\'s width, in MeV of the fit')


def z_pole(MH, mt, als, dal, MZ):
    l, t, s, a, z = log(MH/125.7), (mt/173.2)**2 - 1, als/0.1184 - 1, dal/0.059 - 1, MZ/91.1876 - 1
    T = dict(Ge=(83.966, -0.047, 0.807, -0.095, -0.01, 0.25, -1.1, 285),
             Gnu=(167.157, -0.055, 1.26, -0.19, -0.02, 0.36, -0.1, 503))
    H, f = MH/125.7 - 1, None
    f = (1, l, l*l, l**4, H, t, t*t, t*l, t*l*l, s, s*s, s*H, s*t, a, a*H, a*t, z)
    N = dict(GZ=(2494.75, -4.055, -2.117, .122, 1.746, 19.68, -1.63, -.432, .12, 58.61, -4.0, -.32, 8.1, -56.1,
                 1.1, -6.8, 9267),
             Rl=(20751.6, -8.112, -1.174, .155, .16, -37.59, -10.9, 1.27, .29, 732.30, -44, -.61, 5.7, -358,
                 -4.7, 37, 11649),
             Rc=(172.222, -.04049, -.00749, .000832, .0108, .98956, -.151, -.00761, .0008, 2.309, 1.25, .00045,
                 .369, -1.20, .012, -.062, 36.67),
             Rb=(215.850, .04904, .009149, -.000535, -.02676, -2.9221, .200, .0197, -.0011, -1.319, -.84,
                 -.0027, .044, .719, -.0077, -.044, -17.90),
             had=(41489.6, .408, -.320, .0424, 1.32, 60.17, 16.3, -2.31, -.19, -579.58, 38, .010, 7.5, 85.2,
                  9.1, -68, -85957))
    r = {k: c[0] + c[1]*l + c[2]*t + c[3]*s + c[4]*s*s + c[5]*s*t + c[6]*a + c[7]*z for k, c in T.items()}
    r.update({k: sum(x*y for x, y in zip(c, f)) for k, c in N.items()})
    r['GZ'] += given.z_third
    r['had'] /= 0.3893793721e9  # pb into the fit's own unit of 1/energy^2
    return {k: FACTOR['z_pole']*x for k, x in r.items()}

QUARK_ANGLES = dict(b=0.00124, c=-0.000113, s=-0.000224)
number('quark_angles', 1.0, 'not given there', 'loops', 'awramik2006',
       'the effective angles of the b, c, and s quarks less the leptons\', as QUARK_ANGLES times this')
function('w_hadrons', 'loops', 'pdg2026, baikov2008', 'the gluons in the W\'s decay to quarks')
# the fourth order: baikov2008
def w_hadrons(a):
    return 1 + FACTOR['w_hadrons']*(a + 1.409*a**2 - 12.77*a**3 - 79.98*a**4)

number('w_quarks', 705.3/(3*226.29)/w_hadrons(.1202/math.pi), 0.0006, 'loops', 'pdg2026',
       'the weak loops in the W\'s decay to quarks over that to leptons')
number('w_loops', .22629/(80.359**3/(12*math.pi*246.2196**2)), 0.0002, 'loops', 'pdg2026',
       'Eq. (10.68): the W\'s width to a lepton pair over its lowest order')
function('top_width', 'loops', 'gao2013, chen2024top',
         'the top\'s width over its lowest order: the b mass, the W\'s width, electroweak loops, and three '
         'orders of QCD', '1%')


def top_width(als):
    x = als/0.118
    return 1 + FACTOR['top_width']*(-0.0026 - 0.0149 + 0.0168 - 0.0858*x - 0.0209*x*x - 0.00667*x**3)

function('higgs_width', 'loops', 'lhcxswg2017',
         'the Higgs boson\'s width, 4.088 MeV, and its shares at 125 GeV', 'not given there')
# the masses and the coupling at which the shares were computed, in the unit in which v is 246.22
HIGGS_POINT = dict(mb=4.18, mc=1.279, mtau=1.77682, als=0.118)


def higgs_width(M, MW, MZ, mb, mc, mtau, als):
    """(width, shares) at mass M: those at 125 GeV, carried by phase space, with the pairs of W and Z off shell and
    each pair of fermions by the square of its mass."""
    B = dict(bb=0.5824, WW=0.2137, gg=0.0819, tautau=0.0627, cc=0.0289, ZZ=0.0262, aa=0.00227, Za=0.00153,
             mumu=0.000218)
    off = lambda x: (3*(1 - 8*x + 20*x*x)/sqrt(4*x - 1)*math.acos((3*x - 1)/(2*x**1.5))
                     - (1 - x)/(2*x)*(2 - 13*x + 47*x*x) - 1.5*(1 - 6*x + 4*x*x)*log(x))
    r, at = M/125, HIGGS_POINT
    g = {k: b*r for k, b in B.items()}
    for k, x in dict(bb=mb/at['mb'], cc=mc/at['mc'], tautau=mtau/at['mtau'], gg=als/at['als']).items():
        g[k] *= x*x
    g['WW'] *= off((MW/M)**2)/off((80.3625/125)**2)
    g['ZZ'] *= off((MZ/M)**2)/off((91.1879/125)**2)
    g['gg'] *= r*r
    g['aa'] *= r*r
    g['Za'] = B['Za']*r**3*((1 - (MZ/M)**2)/(1 - (91.1879/125)**2))**3
    t = sum(g.values())
    return FACTOR['higgs_width']*4.088*t, {k: x/t for k, x in g.items()}

function('positronium', 'loops', 'adkins2022', 'the orders beyond the first of positronium\'s two rates')


def positronium_para(a, x, l):
    return FACTOR['positronium']*(2*a*a*l + 5.3986*x*x - 3*a**3/(2*pi)*l*l - 7.919*a**3/pi*l)


def positronium_ortho(a, x, l):
    return FACTOR['positronium']*(-10.286615*x - a*a/3*l + 45.06*x*x - 3*a**3/(2*pi)*l*l + 5.517*a**3/pi*l)


# === THE HADRONS ==============================================================================================
# In the uncertainties of the values, every entry from here to the lifetimes is moved by its own error.
_FIRST_HADRON = len(TABLE)
FPI = 0.26979  # fpi_t0, which converts masses in the decay constant's MeV into units of 1/sqrt(8 t0)


def _over_nucleon(*sets):
    """the mean of a baryon over the nucleon of the same lattices, from (mass, its error, nucleon, its error) of
    each."""
    return mean_of(*((m/n, hypot(e, m*d/n)/n) for m, e, n, d in sets))


# --- baryons and vector mesons: ratios to the nucleon or to the Xi of the same calculation
number('Lambda_N', *_over_nucleon((1110.0, 4.2, 941.7, 7.6), (1107.9, 8.4, 938.92, 0),
                                  (1114, hypot(15, 5), 936, 33)), 'lattice', 'bali2023, etmc2023b, durr2008',
                                  'the mass of the Lambda over the nucleon\'s')
number('Sigma_N', *_over_nucleon((1188.4, 4.8, 941.7, 7.6), (1187, 12, 938.92, 0),
                                 (1169, hypot(18, 15), 936, 33)), 'lattice', 'bali2023, etmc2023b, durr2008',
                                 'the mass of the Sigma over the nucleon\'s')
number('Xi_N', *_over_nucleon((1316.9, 0, 941.7, 7.6), (1317, 18, 938.92, 0), (1318, 0, 936, 33)), 'lattice',
       'bali2023, etmc2023b, durr2008',
       'the mass of the Xi over the nucleon\'s; two of the groups set their MeV by it')
number('Omega_N', *_over_nucleon((1678.0, 10.0, 941.7, 7.6), (1676, hypot(20, 15), 936, 33)), 'lattice',
       'bali2023, durr2008', 'the mass of the Omega over the nucleon\'s')


def _over_xi(first, second):
    """a resonance over the Xi: (mass, error) of durr2008, whose Xi is 1318, and of etmc2023b, whose Xi is
    1317(18)."""
    m, e = (1318*z for z in mean_of((first[0]/1318, first[1]/1318),
                                    (second[0]/1317, hypot(second[1], second[0]*18/1317)/1317)))
    return m/1318, e/1318

number('Delta_Xi', *_over_xi((1248, hypot(97, 61)), (1218, 61)), 'lattice', 'durr2008, etmc2023b',
       'the mass of the Delta over the Xi\'s')
number('SigmaS_Xi', *_over_xi((1427, hypot(46, 35)), (1360, 38)), 'lattice', 'durr2008, etmc2023b',
       'the mass of the Sigma* over the Xi\'s')
number('XiS_Xi', *_over_xi((1565, hypot(26, 15)), (1550, 16)), 'lattice', 'durr2008, etmc2023b',
       'the mass of the Xi* over the Xi\'s')
number('Kstar_Xi', 906/1318, hypot(14, 4)/1318, 'lattice', 'durr2008', 'the mass of the K* over the Xi\'s')
number('w0_t0', 1/.8291, .0010/.8291**2, 'lattice', 'hotqcd2026',
       'Eq. (3.1): w0 over sqrt(t0), three flavors, both on one set of lattices')


def _rho(m, e, unit, d):
    """(m, e) in MeV over the Xi; unit: sqrt(8 t0) in 1/MeV of the group, with its relative error d."""
    x = m*unit/(given.Xi_N*1.9552)
    return x, x*hypot(e/m, d)

number('rho_Xi', *mean_of((775/1318, hypot(29, 13)/1318), _rho(769., 19., FPI/130.5, .008),
                          _rho(781.6, 10.0, .1736/197.3269804*sqrt(8)/given.w0_t0, .0009/.1736)), 'lattice',
                          'durr2008, werner2020, clqcd2025rho',
                          'the mass of the rho over the Xi\'s, from one mass and two resonances of scattered pions')
# d ln M/d ln m for the light quarks' mean mass and the strange quark's: sigma terms over masses (bali2023,
# flag2024), and estimates by the symmetry of the three light quarks, with errors of their size, for the
# resonances.
SIGMA = dict(Lambda=(28.2/1110.0, 144/1110.0), Sigma=(25.9/1188.4, 229/1188.4), Xi=(11.2/1316.9, 311/1316.9),
             Omega=(6.9/1678.0, 421/1678.0), Delta=(.034, 0), rho=(.036, 0), Kstar=(.015, .155),
             SigmaS=(.020, .098), XiS=(.009, .179), omega=(.036, 0), phi=(0, .274))


# --- mesons, in units of the pion's decay constant or of sqrt(8 t0) of the same lattices
# from rqcd2021's pion and kaon to those of POINTS['fpi']
_DK, _DPI = (494.6/130.5*FPI)**2 - (494.2/475)**2, (135/130.5*FPI)**2 - (134.8/475)**2
_DE = (4*_DK - _DPI)/3
number('eta_fpi', *(z/FPI for z in mean_of((551/130.4*FPI, 16/130.4*FPI), (sqrt(1.168**2 + _DE), .015))),
       'lattice', 'ottnad2025, rqcd2021', 'the mass of the eta over the pion\'s decay constant')
number('etap_fpi', *(z/FPI for z in mean_of((972/130.4*FPI, 20/130.4*FPI),
                                            (sqrt(1.958**2 + 2*_DK - _DE), .055))), 'lattice',
       'ottnad2025, rqcd2021', 'the mass of the eta\' over the pion\'s decay constant')
number('phi_fpi', 1023.2/130.4, 4.9/130.4, 'lattice', 'chakraborty2017',
       'the mass of the phi over the pion\'s decay constant')
number('omega_w0', 778.0*0.1736/197.3269804, 11.2*0.1736/197.3269804, 'lattice', 'yan2024',
       'the pole of the omega times w0')
# sqrt(8 t0) in 1/GeV of hatton2020, by the decay constant, and of clqcd2025, by w0
_U1, _U2 = FPI/.1305, .1736/.1973269804*sqrt(8)*.8291
SLOPE_C, SLOPE_U = 2*1.16, 2*1.09  # d(mass)/d(running mass of the quark) of the J/psi and of the Upsilon
_JPSI = mean_of((3.0969*_U1 + 2*1.16*(1.273*_U1 - 1.2719*_U1), 2*1.16*.0078*_U1),
                (3.0898*_U2 + 2*1.16*(1.273*_U1 - 1.2933*_U2), hypot(.0031, 2*1.16*.0119)*_U2))
number('Jpsi_mc', _JPSI[0]/(1.273*_U1), _JPSI[1]/(1.273*_U1), 'lattice', 'hatton2020, clqcd2025',
       'the J/psi over m_c(m_c) at PLACE_C, from the pairs 3096.9 at 1.2719(78) and 3089.8(3.1) at '
       '1.2933(119)')
number('Ups_mb', 9460.40/4202.0, 21*9460.40/4202.0**2, 'lattice', 'hatton2021',
       'the Upsilon over m_b(m_b) at PLACE_U: the pair of masses that one lattice gives')
PLACE_C, PLACE_U = 1.273/.1305*FPI, 4.202/.1305*FPI  # m_c(m_c) and m_b(m_b) there times sqrt(8 t0)


# --- the splittings by m_d - m_u and by electromagnetism
# of the m_d - m_u = 2.41 MeV of borsanyi2015's own group (arXiv:1604.07112)
_DM = hypot(hypot(.06, .04), .09)/2.41


def _charge(split, error):
    """a scalar charge from borsanyi2015's splitting over m_d - m_u."""
    return split/2.41, split/2.41*hypot(error/split, _DM)

number('split_qcd', *mean_of(_charge(2.52, hypot(.17, .24)), (1.085, .114), (1.083, .069)), 'lattice',
       'borsanyi2015, flag2024',
       'the scalar charge of the nucleon, by which m_d - m_u at 2 GeV enters m_n - m_p')
number('split_S', *mean_of(_charge(8.09, hypot(.16, .11)), (3.98, .23), (2.75, hypot(.25, .08))), 'lattice',
       'borsanyi2015, bali2023b, smail2023', 'the scalar charge by which m_d - m_u enters Sigma- less Sigma+')
number('split_X', *mean_of(_charge(5.53, hypot(.17, .17)), (2.57, .11), (1.52, hypot(.11, .08))), 'lattice',
       'borsanyi2015, bali2023b, smail2023', 'the scalar charge by which m_d - m_u enters Xi- less Xi0')
number('light_X', 1.14*0.4111/197.3269804, hypot(.16, .09)*0.4111/197.3269804, 'lattice', 'borsanyi2015',
       'the electromagnetic part of Xi- less Xi0, times sqrt(8 t0)')
number('split_qed', -1.00*0.4111/197.3269804, hypot(.07, .14)*0.4111/197.3269804, 'lattice', 'borsanyi2015',
       'the electromagnetic part of m_n - m_p, times sqrt(8 t0)')


# --- the nucleon's charges, moments, and radii, and the pion
number('g_A', *mean_of((1.263, .010), (1.265, .020)), 'lattice', 'flag2024',
       'the nucleon\'s axial charge, four and three flavors')
GA_SLOPE = .10  # d g_A/d ln m_ud by chiral perturbation theory; its error is as large, on a step of 0.6%
number('axial_rc', 1.020, .006, 'model', 'cirigliano2022', 'the radiative correction of g_A/g_V')
number('g_T', *mean_of((.981, .021), (.993, .015)), 'lattice', 'flag2024',
       'the nucleon\'s tensor charge, four and three flavors, at 2 GeV')
number('c1_mN', -.920*.9417, hypot(.059, .096)*.9417, 'lattice', 'bali2023',
       'the constant c_1 times the nucleon\'s mass')
number('spin_quarks', *mean_of((.286, .047), (.405, .045), (.355, .043)), 'lattice',
       'park2025, liang2018, barone2026', 'the quarks\' share of the proton\'s spin')
number('mu_p', *mean_of((2.849, hypot(.092, .052)), (2.739, hypot(.063, .018))), 'lattice',
       'alexandrou2026, djukanovic2024', 'the proton\'s magnetic moment, in nuclear magnetons')
number('mu_n', *mean_of((-1.819, hypot(.076, .029)), (-1.893, hypot(.039, .058))), 'lattice',
       'alexandrou2026, djukanovic2024', 'the neutron\'s magnetic moment, in nuclear magnetons')
# sqrt(8 t0) in fm of djukanovic2024, of wang2021, and of alexandrou2026
_M, _R, _E = .14464*sqrt(8), .14389*sqrt(8), .14436*sqrt(8)
_H = .1715*.8291*sqrt(8)  # and of koponen2016


def _radius(first, second):
    """a radius over sqrt(8 t0): (fm, error) of alexandrou2026 and of djukanovic2024b."""
    return mean_of((first[0]/_E, first[1]/_E), (second[0]/_M, second[1]/_M))

number('rE_p', *_radius((.860, hypot(.038, .023)), (.820, .014)), 'lattice', 'alexandrou2026, djukanovic2024b',
       'the proton\'s electric radius over sqrt(8 t0)')
number('rM_p', *_radius((.870, hypot(.053, .015)), (.8111, .0089)), 'lattice',
       'alexandrou2026, djukanovic2024b', 'the proton\'s magnetic radius over sqrt(8 t0)')
number('rM_n', *_radius((.913, hypot(.067, .019)), (.8167, .012)), 'lattice', 'alexandrou2026, djukanovic2024b',
       'the neutron\'s magnetic radius over sqrt(8 t0)')
number('r2_n', *mean_of((-.147/_E**2, .048/_E**2), (-.115/_M**2, hypot(.013, .007)/_M**2)), 'lattice',
       'alexandrou2026, djukanovic2024b', 'the mean square of the neutron\'s electric radius over 8 t0')
_PION2 = mean_of((.403/_H**2, hypot(.018, .006)/_H**2), (.430/_R**2, hypot(.005, .013)/_R**2))
number('r_pi', sqrt(_PION2[0]), _PION2[1]/2/sqrt(_PION2[0]), 'lattice', 'koponen2016, wang2021',
       'the pion\'s radius over sqrt(8 t0)')
PIPI_AT = 139.57/130.4  # M_pi/f_pi at which a02 is quoted (arXiv:1506.00408, Eq. (26))
number('a02', *mean_of((-.0441, .0004), (-.04385, .00047)), 'lattice', 'flag2021',
       'the scattering length of two pions times M_pi; it goes as (M_pi/f_pi)^2')
number('pi0_amplitude', 1.000, .015, 'lattice', 'arXiv:1903.09471, 2305.04570, 2308.12458, 2411.06349, lin2026',
       'the amplitude of pi0 -> 2 gamma over that of the anomaly')
number('em_pion', *mean_of((4.622*.40795/197.3269804, .095*.40795/197.3269804),
                           (4.534*.40698/197.3269804, hypot(.042, .043)*.40698/197.3269804)), 'lattice',
                           'frezzotti2022, feng2022',
                           'the electromagnetic part of the charged pion\'s mass, times sqrt(8 t0)')
number('kaon_split', -5.950e3/2.380/197.3269804*.40795, .076*5.950e3/2.380/197.3269804*.40795, 'lattice',
       'giusti2017', 'Eq. (3): M_K+^2 - M_K0^2 for each unit of m_d - m_u, times sqrt(8 t0)')
number('kaon_light', (2.047 + .154*1.2612)*1e-3*1e6*(.40795/197.3269804)**2, .16e-3*1e6*(.40795/197.3269804)**2,
       'lattice', 'giusti2017', 'the electromagnetic part of M_K+^2')
number('kaon0_light', .154*1.2612e-3*1e6*(.40795/197.3269804)**2, .033e-3*1e6*(.40795/197.3269804)**2,
       'lattice', 'giusti2017', 'the electromagnetic part of M_K0^2')
number('pi_photons', .0153, .0019, 'lattice', 'dicarlo2019', 'the photons and the W in pi -> mu nu')


# --- the muon's moment, in 1e-11
number('amu_qed', 116584718.8, .2, 'loops', 'aliberti2025',
       'the share of photons and leptons, a function of alpha and of the leptons\' masses')
number('amu_weak', 154.4, .4, 'loops', 'aliberti2025', 'the share of the W, the Z, and the Higgs boson')
number('amu_hvp', 7132., 61., 'lattice', 'aliberti2025',
       'the hadrons\' polarization, by lattice QCD, at HVP_AT')
HVP_AT = 105.6583755*.1724/197.3269804  # the muon's mass times w0, the unit of that mean
HVP_PION = -.3  # its slope d ln/d ln M_pi in a fixed unit; the step is 0.3%
number('amu_hvp_nlo', (-99.6 + 12.4)/7132., 1.3/7132., 'loops', 'aliberti2025',
       'the next two orders of the hadrons\' polarization over the first')
number('amu_hlbl', 122.5 + 2.6, 9.0, 'lattice', 'aliberti2025', 'the hadrons\' light by light, with its next order')


# --- weak decays
number('box_V', .02439, .00019, 'lattice', 'ma2023',
       'Eq. (21): the inner radiative correction of the vector coupling')
number('outer', .015056, .0001, 'loops', 'czarnecki2018',
       'the outer radiative correction, over the phase space of the neutron')
number('fBs_fB', *mean_of((1.209, .005), (1.201, .016)), 'lattice', 'flag2024', 'f_Bs over f_B')
number('R_D', .2938, .0054, 'lattice', 'flag2024', 'Eq. (223): R(D) from the lattice\'s form factors alone')
number('R_Dst', *mean_of((.275, .015), (.2582, .0051)), 'lattice', 'flag2024',
       'R(D*), from the lattice\'s form factors alone')
number('X_s_gamma', 3.54, .14, 'loops', 'misiak2026',
       'the rate of B -> X_s gamma above 1.6 GeV, in 1e-4, at PLACE_S')
# m_b(m_b) over v, alpha_s, and |V_ts* V_tb| there
PLACE_S = dict(mb=4.2057/246.2196, als=.1179, vts=.9822*.04164)
KINETIC = (1.0344, 1.749)  # slopes of ln of the kinetic mass of the b in ln m_b(m_b) and in alpha_s
number('kappa_plus', 5.173e-11/.225**8/.0507*127.925**2*.23116**2,
       .01*5.173e-11/.225**8/.0507*127.925**2*.23116**2, 'loops', 'buras2015',
       'Eq. (2.2): K+ -> pi+ nu nu over K+ -> pi0 e+ nu, and over alpha^2/s^4')
number('X_top', 1.481, .005, 'loops', 'buras2015', 'the loop of the top at TOP_AT; it goes as M_t^1.15')
TOP_AT = 173.34/246.2196
number('P_charm', .38049, .0087, 'loops', 'buras2015', 'Appendix B: the loop of the charm quark at CHARM_AT')
CHARM_AT = dict(mc=1.30/246.2196, als=.1176, lam=.225)


def p_charm(mc, als, lam):
    """the loop of the charm quark at short distances; mc over v."""
    a, b = log(mc/CHARM_AT['mc']), log(als/CHARM_AT['als'])
    shape = 1 + 1.6624*a - 2.3537*b - 1.5862*a*b + 1.5036*a*a - 4.3477*b*b
    return given.P_charm*math.exp(.5081*a + 1.0192*b)*shape*(CHARM_AT['lam']/lam)**4

number('dP_charm', .04, .02, 'model', 'buras2015',
       'the long-distance part of the charm quark\'s loop, estimated there')
number('A0_phase', -6.98e-11/2.99e-7, 2.334e-4*hypot(hypot(.62, 1.44)/6.98, hypot(.32, .59)/2.99), 'lattice',
       'rbc2020', 'Im A_0/Re A_0 of K -> 2 pi, at EPS_AT[0]')
number('A2_phase', -8.34e-13*1.027/1.50e-8, 5.71e-5*hypot(hypot(1.03/8.34, .146/1.50), .05), 'lattice',
       'flag2024', 'Im A_2/Re A_2, at EPS_AT[1]')
EPS_AT = (.000663, .000663)
number('iso_lead', 1/(3*sqrt(2)), .55*1/(3*sqrt(2)), 'loops', 'cirigliano2020',
       'the mixing of the pi0 and the eta: times (m_d - m_u)/(m_s - m_ud) and Re A_0/Re A_2. The '
       'electromagnetic parts are left out and kept in the error')
number('A0_A2', 19.9, hypot(2.3, 4.4), 'lattice', 'rbc2020', 'Re A_0 over Re A_2')
_UNIT = FPI/.1305
# the masses at which R_D and R_Dst were computed
MES_AT = dict(B=5.27972*_UNIT, D=1.86966*_UNIT, Dst=2.01026*_UNIT, tau=1.77693*_UNIT, c=1.273*_UNIT)
SLOPE_D = 1.15  # d(mass of the D)/d(mass of the c)


# --- the lifetimes of the b hadrons
# in ps where v is 246.2196 GeV, at PLACE_B; checks/lifetimes.py computes them from the coefficients of the four
# sources
PLACE_B = dict(mb=4.19404/246.2196, mc=1.27962/246.2196, als=0.1191263, vcb=0.04192480)
# the slopes there in ln m_b, ln m_c, alpha_s, and ln |V_cb|
B_SLOPES = dict(tauB0=(-10.2192, 2.0784, -35.1611, -3.1332), rP=(-0.3022, 0.0730, -1.4667, 0.0000),
                rS=(-0.0563, 0.0167, -0.2387, 0.0000), rL=(0.2172, -0.0644, 0.9206, 0.0000),
                tauBc=(-0.3183, -0.7909, -1.0786, -0.1303))
_LIFETIMES = 'egner2025, moretti2026, lenz2026, dulibic2026'
number('tauB0', 1.56661, 0.0968, 'loops', _LIFETIMES, 'the lifetime of the B0, by the expansion in 1/m_b')
number('rP', 1.06836, 0.0282, 'loops', _LIFETIMES, 'that of the B+ over it')
number('rS', 1.01250, 0.0085, 'loops', _LIFETIMES, 'that of the B_s over it')
number('rL', 0.94855, 0.0164, 'loops', _LIFETIMES, 'that of the Lambda_b over it')
number('tauBc', 0.29367, 0.1212, 'loops', _LIFETIMES,
       'the lifetime of the B_c; the kinetic energy in it, 0.40(8) GeV, is from potential models')
number('darwin', .153 - .176, .080, 'lattice', 'gambino2017, finauri2023',
       'the Darwin term of the B by lattice QCD, less the one from data that tauB0 holds, in GeV^3')
DARWIN_SLOPE = .00763/.019  # d tau(B0)/d of it, in ps/GeV^3
number('sigma8', .8111, .0008, 'loops', 'planck2018',
       'the clustering of matter in one solution of the equations of structure, at S8_AT')
S8_AT = dict(ob=.02237, oc=.1200, h=.6736, ns=.9649, A=2.100)  # its densities, H0/100, tilt, and 1e9 A_s
HADRONS = tuple(TABLE)[_FIRST_HADRON:]


# === THE MICROWAVE BACKGROUND =================================================================================
# The unit of density in the fits: kT/m_e, omega_gamma there, and 3 rho_b/4 rho_gamma over omega_b in the definition
# of theta_MC. An omega is a density over that of the photons, times FIT_GAMMA, for our values and for the measured
# ones. It is no date.
FIT_T, FIT_GAMMA, THETA_LOAD = 4.59628e-10, 2.4728e-5, 3e4
function('last_scattering', 'loops', 'hu1996, eisenstein1998',
         'the redshifts of last scattering and of the drag as functions of omega_b and omega_m',
         '1.5e-5 in 100 theta_MC')


def last_scattering(b, m):
    g1, g2 = 0.0783*b**-0.238/(1 + 39.5*b**0.763), 0.560/(1 + 21.1*b**1.81)
    b1, b2 = 0.313*m**-0.419*(1 + 0.607*m**0.674), 0.238*m**0.223
    k = FACTOR['last_scattering']
    return k*1048*(1 + 0.00124*b**-0.738)*(1 + g1*m**g2), k*1291*m**0.251/(1 + 0.659*m**0.828)*(1 + b1*b**b2)

number('cmb_ruler', 147.049/2997.92458, 'not given there', 'loops', 'planck2018',
       'the sound horizon at the drag in one solution of the equations, at CMB_POINT, over c/(100 km/s/Mpc)')
CMB_POINT = dict(N_eff=3.046, ob=0.022383, oc=0.12011, h=0.6732, nu=1.1742e-7)
# 2.7 K, the unit of temperature in the fit of eisenstein1998's transfer function, as kT/m_e
TRANSFER_T = 2.7*8.617333262e-14/0.51099895069e-3


# === ATOMS ====================================================================================================
# Positronium's intervals over alpha^2 m_e. The series was summed at the alpha of LEVELS_ALPHA.
LEVELS_ALPHA = 1/137.035999177
_HARTREE = 6.579683920499856e9  # alpha^2 m_e c^2/h at that alpha, in MHz
number('ps_triplet', 203391.69/(_HARTREE*LEVELS_ALPHA**2), .46/(_HARTREE*LEVELS_ALPHA**2), 'loops',
       'karshenboim2005, adkins2022', 'the triplet less the singlet of the ground state, over alpha^4 m_e')
number('ps_1s_2s', 1233607222.12/_HARTREE, .58/_HARTREE, 'loops', 'adkins2022',
       '1 3S1 to 2 3S1, over alpha^2 m_e')
number('ps_2s_2p0', 18498.25/(_HARTREE*LEVELS_ALPHA**2), .08/(_HARTREE*LEVELS_ALPHA**2), 'loops', 'adkins2022',
       '2 3S1 to 2 3P0, over alpha^4 m_e')
number('ps_2s_2p1', 13012.41/(_HARTREE*LEVELS_ALPHA**2), .08/(_HARTREE*LEVELS_ALPHA**2), 'loops', 'adkins2022',
       '2 3S1 to 2 3P1, over alpha^4 m_e')
number('ps_2s_2p2', 8626.71/(_HARTREE*LEVELS_ALPHA**2), .08/(_HARTREE*LEVELS_ALPHA**2), 'loops', 'adkins2022',
       '2 3S1 to 2 3P2, over alpha^4 m_e')
number('ps_2s_1p1', 11185.37/(_HARTREE*LEVELS_ALPHA**2), .08/(_HARTREE*LEVELS_ALPHA**2), 'loops', 'adkins2022',
       '2 3S1 to 2 1P1, over alpha^4 m_e')
number('uranium_shift', 265.3/(510998.95069*LEVELS_ALPHA**2), 0.5/(510998.95069*LEVELS_ALPHA**2), 'loops',
       'shabaev2019', 'the 1S level of U91+ above Dirac\'s, without the size of the nucleus, over alpha^2 m_e')


# === THE WEAK ANGLE AT LOW ENERGY, AND THE RATE OF HADRONS ====================================================
number('angle_zero', 0.238915, 2e-4, 'loops', 'erler2024',
       'the weak angle at rest, where that at M_Z is LOW_ANGLE_AT')
number('angle_moller', 0.238814, 2e-4, 'loops', 'erler2024', 'the weak angle at 161 MeV')
number('proton_weak_charge', 0.069678, 9e-4, 'loops', 'erler2024', 'the weak charge of the proton')
LOW_ANGLE_AT = 0.23146
LOW_ANGLE_SLOPES = dict(angle_zero=.93, angle_moller=.9419, proton_weak_charge=-4.0226)  # in the angle at M_Z
function('hadron_series', 'loops', 'pdg2026',
         'the rate of hadrons in e+ e- over that of muon pairs: QCD to the fourth order, massless quarks',
         'the charm quark\'s mass, 0.01 to 0.02')
R_ABOVE = (6.964, 7.380, 8.380, 9.432, 9.996, 10.330, 10.538)  # the energies in GeV above the threshold of charm
R_BELOW = (3.1, 3.2, 3.3, 3.4, 3.5, 3.6, 3.7)  # and below


def hadron_series(a, nf):
    """the factor of QCD on the rate of hadrons, a = alpha_s/pi at the energy, nf massless flavors."""
    charges = (2/3, -1/3, -1/3, 2/3, -1/3)[:nf]
    eta = sum(charges)**2/(3*sum(q*q for q in charges))
    c2 = 1.9857 - 0.1152*nf
    c3 = -6.63694 - 1.20013*nf - 0.00518*nf**2 - 1.240*eta
    c4 = -156.61 + 18.775*nf - 0.7974*nf**2 + 0.0215*nf**3 - (17.828 - 0.575*nf)*eta
    return 1 + FACTOR['hadron_series']*(a + c2*a**2 + c3*a**3 + c4*a**4)


# === THE LIGHT ELEMENTS =======================================================================================
# Two networks of nuclear reactions. They hold the measured rates, m_n - m_p, and the binding of the deuteron, so
# these three values test the baryon density and the expansion.
number('deuterium_yeh', 2.506, 0.083, 'network', 'lbt2026',
       'D/H in 1e-5 at 1e10 eta = 6.104 and tau_n = 878.3 s')
number('deuterium_pitrou', 2.439, 0.037, 'network', 'pitrou2021',
       'D/H in 1e-5 at 1e10 eta = 6.1374 (its omega_b = 0.02242) and 879.4 s')
number('lithium_yeh', 4.926, 0.72, 'network', 'yeh2021', '7Li/H in 1e-10 at 1e10 eta = 6.123 and 879.4 s')
number('lithium_pitrou', 5.464, 0.220, 'network', 'pitrou2021',
       '7Li/H in 1e-10 at 1e10 eta = 6.1374 (its omega_b = 0.02242) and 879.4 s')
# 1e10 eta and tau_n in s at which each is quoted
ELEMENT_PLACES = dict(deuterium_yeh=(6.104, 878.3), lithium_yeh=(6.123, 879.4), helium=(6.129, 879.4),
                      deuterium_pitrou=(6.1374, 879.4), lithium_pitrou=(6.1374, 879.4))
# powers of eta and of tau_n (yeh2021, Eqs. (11) and (13))
ELEMENT_SLOPES = dict(deuterium=(-1.634, 0.418), lithium=(2.118, 0.429))
number('helium', 0.24696, 0.0002, 'network', 'fields2020',
       'Eq. (16): the share of helium by mass at 1e10 eta = 6.129 and 879.4 s, with the three '
       'neutrinos of the Standard Model')
HELIUM_POWERS = (0.039, 0.729)  # of eta and of tau_n


# === THE LYMAN-ALPHA FOREST ===================================================================================
number('forest_power', 0.3495, 'not given there', 'loops', 'rogers2025',
       'the power of matter at z = 3 and 0.009 s/km, in one solution of the equations of structure, at '
       'FOREST_AT')
number('forest_slope', -2.3052, 'not given there', 'loops', 'rogers2025',
       'the slope of the power of matter there, at FOREST_AT')
FOREST_AT = dict(ob=0.022383, oc=0.12011, h=0.6732, A=2.1005, ns=0.96605, running=0.0)
