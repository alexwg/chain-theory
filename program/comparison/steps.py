"""steps: the chain from the postulate to each value. A step names the steps that it rests on, says what it does and
where the paper derives it, and gives its numbers at our solution. {eq:alpha} in a text stands for the number of the
equation with this label in the paper (texlabels.with_numbers).
"""
from theory import counts, gravity, masses, mixing
from theory.counts import ALPHA, INSERTION, KEPT, KEPT_OF, LEPTON, N_RECORDS, NUCLEON, PROTON, QUARK, REGISTER
from theory.inputs import INPUTS, bits
from .measured import EV, GEV, MEV
from .texlabels import with_numbers
from .values import GROUP_OF


def counted_weights():
    """the number of records with each weight, as text."""
    together = {}
    for n, k in counts.RECORDS:
        together[k] = together.get(k, 0) + n
    return ' + '.join('%d%s' % (n, ' sqrt%d' % k if k > 1 else '') for k, n in sorted(together.items()))


# name: (what it rests on, what it does, its numbers as a function of values.Ours)
STEPS = {
    'postulate': (
        (),
        'The postulate, with all that it takes in, {tab:readings}',
        lambda o: '%.2f bits in %d inputs' % (bits(), len(INPUTS))),
    'records': (
        ('postulate',),
        'Two measurements of light on links of a qutrit and a qubit leave records, and each record counts by the '
        'ways in which it comes back, {tab:alphahand}',
        lambda o: '%d records, weights %s' % (N_RECORDS, counted_weights())),
    'networks': (
        ('postulate',),
        'The networks of the charged fermions leave this many ways open at a measurement, {eq:S1}',
        lambda o: 'leptons %s, quarks %s' % (LEPTON, QUARK)),
    'alpha': (
        ('records',),
        'alpha(0) is the sum of the roots of these ways over N, {eq:alpha}',
        lambda o: '1/alpha(0) = %.9f, N = %d' % (1/ALPHA, REGISTER)),
    'bit scale': (
        ('alpha',),
        'The light of the electron sets the scale of one bit: alpha(0) [35 + 2 ln(M_a/m_e)] = [1 - alpha(0)^3]^2, '
        '{eq:lightG}',
        lambda o: 'M_a = %.6g m_e = %.4g GeV' % (o.s.Ma, o.s.Ma*GEV)),
    'G': (
        ('bit scale',),
        'The area of one bit is 1/M_a^2 = 4 ln2 G, {eq:G}',
        lambda o: 'G m_e^2 = %.8g' % o.s.newton),
    'muon': (
        ('networks', 'alpha'),
        'm_mu/m_e = (963/67)^2 exp(3 alpha_eff/8 pi), {eq:muon}',
        lambda o: '1/alpha_eff(m_mu) = %.4f, m_mu/m_e = %.7f' % (1/masses.ALPHA_AT_MUON, o.s.muon)),
    'tau': (
        ('networks', 'muon', 'hadrons\' unit'),
        'm_tau: the count (3969/67)^2 at m_mu, run to the pole, less the hadrons\' share, {eq:taupred}',
        lambda o: 'm_tau/m_e = %.4f' % o.s.m_tau),
    'proton': (
        ('records', 'networks', 'alpha'),
        'm_p/m_e = (2871/67)^2 less the events of the photon at the junction, {eq:proton}',
        lambda o: 'count %d, m_p/m_e = %.8f' % (NUCLEON, PROTON)),
    'insertion': (
        ('networks',),
        'The vev as counted, (46640/67)^2 m_e, at m_H, {eq:massform}',
        lambda o: 'S = %d, v(m_H) = %.4f GeV' % (INSERTION, counts.V_COUNT*GEV)),
    'texture': (
        ('networks', 'postulate'),
        'The two mass matrices of the quarks from the counts, {eq:texture}, with rho = %d/%d' % (KEPT, KEPT_OF),
        lambda o: 'eigenvalues in units of (1125/67)^2 m_e: up %s, down %s'
        % tuple('(%s)' % ', '.join('%.6g' % x for x in v) for v in (o.s.u, o.s.d))),
    'strong coupling': (
        ('bit scale', 'alpha', 'quark masses', 'running'),
        'alpha_s = 2 alpha at M_a, {eq:alphas}, run down',
        lambda o: '1/alpha(M_a) = %.3f, alpha_s(M_Z) = %.5f' % (o.s.at_Ma[0], o.s.alpha_s)),
    'weak angle': (
        ('bit scale', 'alpha', 'running'),
        'sin^2 theta_W = 1/2 - 3 e^2/(16 ln2) at M_a, {eq:weak}, with its next order, {tab:dressing}, run down',
        lambda o: '%.5f at M_a, %.5f at M_Z' % (o.s.at_Ma[2], o.s.s2)),
    'running': (
        ('postulate',),
        'The running of the couplings by the gauge group and the charges of the networks: the lowest orders '
        'computed, the higher ones borrowed',
        lambda o: 'couplings and masses solved together in %d rounds' % o.s.rounds),
    'quark masses': (
        ('texture', 'proton', 'strong coupling'),
        'The counts are masses at the strength of color where a swap at the end of the string is sure, and for '
        'light at m_p, {eq:quarkscale}; QCD and the photon run them',
        lambda o: 'm_s(2 GeV) = %.3f MeV, m_c(m_c) = %.4f GeV, m_b(m_b) = %.4f GeV, m_t(m_t) = %.2f GeV'
        % (o.values['m_s'], o.s.mc*GEV, o.s.mb*GEV, o.s.mt*GEV)),
    'top': (
        ('quark masses',),
        'The pole mass of the top from its running mass',
        lambda o: '%.3f GeV' % (o.s.Mt*GEV)),
    'Higgs boson': (
        ('bit scale', 'top', 'strong coupling', 'running'),
        'lambda = 0 at M_a, {eq:lambdaH}, run down',
        lambda o: 'm_H = %.3f GeV' % (o.s.Mh*GEV)),
    'vev': (
        ('insertion', 'top', 'Higgs boson', 'running'),
        'The counted vev is that at m_H with the electron\'s weak cloud; from it follows the vev of G_F',
        lambda o: 'v = %.4f GeV' % (o.s.v*GEV)),
    'poles': (
        ('vev', 'weak angle', 'alpha', 'hadrons\' share'),
        'The masses of the Z and the W from the couplings and the vev',
        lambda o: 'M_Z = %.4f, M_W = %.4f GeV' % (o.s.MZ*GEV, o.s.MW*GEV)),
    'hadrons\' unit': (
        ('proton',),
        'The unit of length of lattice QCD, by the mass of the nucleon at our own light quarks',
        lambda o: '1/sqrt(8 t0) = %.5g m_e' % (1/o.s.flow())),
    'hadrons\' share': (
        ('hadrons\' unit', 'strong coupling', 'quark masses'),
        'The hadrons\' share of the running of alpha: lattice QCD below 3 GeV, perturbative QCD above',
        lambda o: '%.6f' % o.s.dhad),
    'Z and W': (
        ('poles', 'top', 'Higgs boson', 'strong coupling'),
        'The widths and asymmetries of the Standard Model at our couplings, {tab:weak}',
        lambda o: 'effective weak angle %.5f' % o.s.Z['angle']),
    'neutrinos': (
        ('networks', 'weak angle', 'vev', 'bit scale'),
        'The neutrinos\' mass matrix, {eq:csd3}, at the scale 67^2 2 sin^2 theta_W(M_a) v^2 r/M_a, {eq:nuscale}',
        lambda o: 'scale %.3f meV, kappa %.5f, masses %s meV'
        % (o.s.nu['scale']*EV*1e3, o.s.nu['kappa'], ', '.join('%.2f' % (m*EV*1e3) for m in o.s.nu['m']))),
    'mixing': (
        ('texture',),
        'The mixing matrix relates the eigenvectors of the two mass matrices, {eq:mixingmatrix}',
        lambda o: 'J = %.3g' % mixing.triangle(o.s.V)[3]),
    'box loops': (
        ('mixing', 'top', 'poles', 'hadrons\' unit'),
        'The loops of the Standard Model at our mixing, top, W, and v, with the constants of the mesons from lattice '
        'QCD',
        lambda o: 'f_pi = %.2f MeV' % (o.s.f_pi()*MEV)),
    'end of inflation': (
        ('postulate', 'G'),
        'Inflation has ended when the twelve placements of a relic have closed, {eq:mX} and {eq:end}',
        lambda o: 'm_X = M_a/(24 x 36)^2 = %.4g GeV'
        % (o.s.Ma*GEV/(counts.UNMEASURED_ARM*counts.WHOLE_ARM)**2)),
    'perturbations': (
        ('end of inflation',),
        'The perturbations of inflation\'s field on its plateau, {eq:plateau}',
        lambda o: '%.2f e-folds before the end' % o.perturbations['N']),
    'matter': (
        ('end of inflation', 'proton'),
        'Twelve closings in each horizon leave twelve units of B - L, {eq:eta}, and 24 exp(-Delta S_X) relics, '
        '{eq:OcOb}',
        lambda o: 'eta = %.4g, omega_c/omega_b = %.4f' % (o.sky.eta, o.sky.ratio)),
    'vacuum': (
        ('networks', 'alpha', 'G'),
        'The final horizon has N_t = (67 e^(1/alpha(0)))^2 bits, {eq:Nt}',
        lambda o: 'G Lambda = %.4g, log2 N_t = %.2f' % (gravity.G_LAMBDA, gravity.LOG2_HORIZON)),
    'sky': (
        ('matter', 'vacuum', 'neutrinos'),
        'The densities at today\'s temperature of the microwave background',
        lambda o: 'H_0 = %.2f, Omega_m = %.4f' % (o.values['H_0'], o.values['Omega_m'])),
    'elements': (
        ('matter', 'neutron'),
        'Two published networks of nuclear reactions, carried to our eta and tau_n',
        lambda o: 'eta = %.4g' % o.sky.eta),
    'hadrons': (
        ('hadrons\' unit', 'quark masses'),
        'The ratios of lattice QCD, at our own quark masses',
        lambda o: 'm_ud = %.4f, m_s = %.3f in 1000/sqrt(8 t0)' % tuple(1e3*x for x in o.s.own)),
    'neutron': (
        ('hadrons', 'mixing', 'vev'),
        'The neutron\'s rate from g_A, |V_ud|, and v, with the measured m_n - m_p in its phase space',
        lambda o: 'tau_n = %.1f s' % o.values['tau_n']),
    'light and atoms': (
        ('alpha',),
        'Quantum electrodynamics at our alpha(0)',
        lambda o: 'alpha(0)^2 = %.9g' % ALPHA**2),
    'general relativity': (
        ('postulate', 'G'),
        'General relativity follows from the pairs that a horizon cuts, {sec:gravity}',
        lambda o: 'every ratio to general relativity is one'),
    'exact': (
        ('postulate',),
        'A symmetry fixes the value, or nothing in the theory changes it from that of the standard theories',
        lambda o: ''),
}
# the last steps of a value; for a key that is missing, OF_GROUP has them
LAST = {
    'alpha': ('alpha',), 'M_Z': ('poles',), 'alpha_s': ('strong coupling',), 'theta_bar': ('exact',),
    'G': ('G',), 'v': ('vev',), 'm_H': ('Higgs boson',), 'm_mu': ('muon',), 'm_tau': ('tau',), 'm_t': ('top',),
    'm_p': ('proton',), 'dalpha_had': ('hadrons\' share',), 'M_W': ('poles',), 'V_tb': ('mixing',),
    'H_width': ('Higgs boson', 'vev', 'quark masses'), 't_width': ('top', 'vev', 'strong coupling'),
    'tau_lifetime': ('tau', 'vev', 'mixing', 'hadrons\' unit'), 'tau_mu/e': ('tau', 'poles'),
    'phi_3': ('mixing',), 'delta': ('neutrinos',), 'A_s': ('perturbations',), 'n_s': ('perturbations',),
    'r': ('perturbations',), 'running': ('perturbations',), 'f_NL_local': ('perturbations',),
    'f_NL_equilateral': ('perturbations',),
    'N_eff': ('neutrinos',), 'deuterium': ('elements',), 'helium': ('elements',), 'lithium': ('elements',),
    'm_beta^2': ('neutrinos',), 'nu_mu_e': ('vev',), 'R_7_10.5': ('strong coupling',),
    'R_3.1_3.7': ('strong coupling',), 'angle_cesium': ('weak angle',), 'angle_E158': ('weak angle',),
    'Q_W_proton': ('weak angle',), 'tau_n': ('neutron',), 'a_mu': ('light and atoms', 'muon', 'hadrons\' unit'),
    'tau_pi0': ('hadrons', 'alpha'), 'tau_pi+': ('hadrons', 'mixing', 'vev'), 'K_to_pi_nunu': ('box loops',),
    'B_to_tau_nu': ('box loops',), 'eps_prime': ('mixing', 'quark masses'),
    'B_to_s_gamma': ('mixing', 'quark masses', 'strong coupling'), 'R_D': ('quark masses', 'tau'),
    'R_Dst': ('quark masses', 'tau')}
for _key in ('m_u/m_d', 'm_s/m_ud', 'm_c/m_s', 'm_b/m_s', 'm_s', 'm_t/m_b'):
    LAST[_key] = ('quark masses',)
for _key in ('V_us', 'V_cb', 'V_ub', 'V_ud', 'V_cd', 'V_cs', 'sin2phi_1', 'phi_2', 'phi_s'):
    LAST[_key] = ('mixing',)
for _key in ('dm_d', 'dm_s', 'Bs_mumu', 'eps_K'):
    LAST[_key] = ('box loops',)
for _key in ('dm21', 'dm31', 's12', 's13', 's23'):
    LAST[_key] = ('neutrinos',)
for _key in ('omega_b', 'omega_c'):
    LAST[_key] = ('matter',)
for _key in ('theta_MC', 'H_0', 'Omega_m', 'S_8'):
    LAST[_key] = ('sky',)
for _key in ('forest_power', 'forest_slope'):
    LAST[_key] = ('sky', 'perturbations')
for _key in ('tau_B0', 'tau_B+/B0', 'tau_Bs/B0', 'tau_Lb/B0', 'tau_Bc'):
    LAST[_key] = ('quark masses', 'mixing', 'strong coupling', 'vev')
OF_GROUP = {
    'the electroweak fit': ('Z and W',), 'hadrons': ('hadrons',), 'decays': ('exact',),
    'particles, neutrinos': ('exact',), 'atoms': ('light and atoms',), 'gravity': ('general relativity',),
    'the early universe': ('exact',), 'the later universe': ('sky',)}


def chain(key):
    """the steps below a value, from the postulate up. Couplings and masses depend on one another and are solved
    together, and each step is listed once."""
    order = []

    def climb(step):
        if step in order or step in path:
            return
        path.append(step)
        for below in STEPS[step][0]:
            climb(below)
        order.append(step)
    path = []
    for step in LAST.get(key) or OF_GROUP[GROUP_OF[key]]:
        climb(step)
    return order


def describe(key, ours):
    """the chain of a value as text."""
    return ['%2d. %s: %s. %s' % (i, step, with_numbers(STEPS[step][1]), STEPS[step][2](ours))
            for i, step in enumerate(chain(key), 1)]
