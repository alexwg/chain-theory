"""Sec. S41 Inputs: the prices and credits in bits, the sums of the tables, and the alternatives to each input."""
import warnings
from itertools import combinations
from math import exp, hypot, log, pi, sqrt

import numpy as np
from scipy.optimize import brentq, fsolve

from ledger import PAPER, bound, close, macros, row
from checks.bits import rows as table_rows
from ours import our, World


w = World()
c, C = w.chain, w.C
L2 = lambda x: log(x, 2)
a0 = c.ALPHA
iA = 1/a0
D = C.DATA
GEV = w.GEV
ME = GEV*1e3
# G and its alternatives: G m_e^2 = exp(35 - f/alpha)/4 ln 2
G = lambda f, d=35: our('G')*exp(d - 35 + ((1 - a0**3)**2 - f)*iA)
for at in ('tab_alternatives', 'bits-rules'):
    row(at, 'G, no measurement shut out (1e-11)', '6.673628', G(1.0))
    row(at, 'G, both measurements at once (1e-11)', '6.673984', G(1 - a0**3))
row('bits-rules', 'G, ours (1e-11)', '6.674339', w.p.alpha_G/(1/C.PLANCK_MASS**2)*C.G_NEWTON)
T9 = 'tab_alternatives'
row(T9, 'G, a measurement shut out by one photon', '4.9e-10', 1e-11*G((1 - a0)**2))
row(T9, 'the turn of a proton, over its value', '3e-7', c.PROTON**(-2))
row(T9, 'no passages at the docks', '6e-16', exp(-35))
row(T9, '15', '2e-9', exp(-20))
row(T9, 'all 36', '2.7', exp(1))
row(T9, 'no way back', '5e-45', exp(35 - iA))
row(T9, 'a path from one pair of a sphere', '12.6', 4*pi)
row(T9, 'out to a whole wave', '39', (2*pi)**2, unit=1.2)
row(T9, 'price', '2.32', L2(5))
# the weak angle without the dressing, and with the other sign
s_ = {}
for s in (0, -1):
    c.WEAK_RESPONSE = s
    q = c.Point()
    s_[s] = q
c.WEAK_RESPONSE = 1
for at in ('tab_alternatives', 'questions-of-formula', 'questions-of-formula', 'bits-rules'):
    row(at, 'sin^2 with no response', '0.258', s_[0].s2)
for at in ('tab_alternatives', 'bits-rules'):
    row(at, "sin^2 with a charge's response", '0.28', s_[-1].s2)
r = lambda q: 100*(q.at_Ma[2]/w.p.at_Ma[2] - 1)
row('tab_alternatives', "the neutrinos' scale then, %", '4', 100*(s_[0].lam_nu/w.p.lam_nu - 1),
    note='by 2 sin^2(M_a) alone, without the running, %.1f'%r(s_[0]))
row('tab_alternatives', "with a charge's response, %", '8', 100*(s_[-1].lam_nu/w.p.lam_nu - 1),
    note='by 2 sin^2(M_a) alone %.1f'%r(s_[-1]))
row('stiffness-ways', "the neutrinos' scale with a charge's response, %", '8', 100*(s_[-1].lam_nu/w.p.lam_nu - 1))
row('neutrinos-scale-dressing', 'the scale with no dressing anywhere, %', '4', 100*(s_[0].lam_nu/w.p.lam_nu - 1))
row('tab_alternatives', 'the unmeasured step (M_a)', '1.07', 1/(2*float(w.p.at_Ma[2])))
row('questions-of-formula', 'sin^2, ours', '0.23127', w.p.s2)
row('questions-of-formula', 'counts of an unmeasured link', '24', (9 - 1)*(4 - 1))
row('questions-of-formula', 'one direction of the closed qubit alone', '0.249', w.p.s2
    + (s_[0].s2 - w.p.s2)*2/3)
# the unit of a charged mass, and v with it
V = lambda k: 100*(((36**3 - k)/(36**3 - 16))**2 - 1)
v0 = 100*(w.own['v']/D['v'][2] - 1)
ev = 100*D['v'][3]/D['v'][2]
for k, p_, s in ((3, '+0.055', '+2300'), (15, '+0.0035', '+143'), (6, '+0.042', '+1700'),
                 (64, '-0.21', '-8500'), (7, '+0.038', '+1500')):
    row('input-budget', 'v with the unit 36^3 - %d, %%'%k, p_, V(k) + v0)
    row('input-budget', 'the same in errors', s, (V(k) + v0)/ev, unit=100 if abs(float(s)) > 1000 else 8)
row('input-budget', 'ours, %', '-0.0008', v0)
row('input-budget', 'ours, errors', '-33', v0/ev)
row('input-budget', 'MS, the loop at (M_a)', '2.66', exp((log(4*pi) - 0.5772156649)/2))
# The constants in two parts. What they hold is in the table of the standard theories, log2(x/2s) with the published
# average x and its error s, and 180 degrees for a phase. Of this, the theory does not return log2 of the largest of 1,
# its difference over s, and its own uncertainty over s (Eq. s-credit); G is taken by the route through color.
# Then the same constants in one code that can be decoded, Elias's delta code. In steps of 2s, the standard theories
# give a constant as the number of its steps from zero, and ours gives the number of steps from its own value to the
# measured one: 1 for none, 2 and 3 for one up and down, 4 and 5 for two, and so on. The receiver goes the steps from
# the same start and has each constant within s. The common grid counts both numbers in whole steps from zero.
B_IN, B_REF, B_HOLD = (float(macros(PAPER)[name]) for name in ('CountIn', 'RefIn', 'ConstBits'))
held = table_rows(PAPER/'figures'/'tab_s_inputs_reference.tex', 3, macros(PAPER))
G_COLOR = (0.064, 0.049)  # the route through color: G over the measured one, less one, and its error
mass = lambda q: w.p.quark_mass(q, 2/GEV)*GEV*1e3
# name in the table: (published average, ours, our own uncertainty where it is the larger one)
PUBLISHED = {
    r'$1/\alpha$': (137.035999177, iA, 0), r'$\sin^{2}\theta_{W}': (0.23122, w.p.s2, 0),
    '$m_{H}$': (125.13, our('m_H'), 0.23), r'$\alpha_{G}': (1, 1 + G_COLOR[0], G_COLOR[1]),
    '$v$': (246.21965, our('v'), 0.0042), r'$\alpha_{s}': (0.1180, our('alpha_s'), 0),
    r'$m_{\mu}': (206.7682827, our('m_mu'), 0), r'$m_{\tau}': (1776.93, our('m_tau'), 0),
    '$m_{s}$': (92.9, our('m_s'), 0), '$|V_{us}|$': (0.22431, our('V_us'), 0), '$|V_{cb}|$': (0.0407, our('V_cb'), 0),
    '$|V_{ub}|$': (0.00389, our('V_ub'), 0), r'$\gamma$': (65.7, our('phi_3'), 0), '$m_{u}$': (2.16, mass('u'), 0),
    '$m_{d}$': (4.70, mass('d'), 0), '$m_{c}(m_{c})$': (1.2730, w.p.mc*GEV, 0),
    '$m_{b}(m_{b})$': (4.183, w.p.mb*GEV, 0), "the top's pole": (172.356, our('m_t'), 0),
    r'$\sin^{2}\theta_{12}$': (0.3088, our('s12'), 0), r'$\sin^{2}\theta_{13}$': (0.02248, our('s13'), 0),
    r'$\sin^{2}\theta_{23}$': (0.470, our('s23'), 0), r'$\delta$': (212, our('delta'), 0),
    r'$\Delta m^{2}_{21}$': (7.537, our('dm21'), 0), r'$\Delta m^{2}_{31}$': (2.511, our('dm31'), 0),
    r'$\omega_{b}$': (0.02237*1.00176, our('omega_b'), 0), r'$\omega_{c}$': (0.1200, our('omega_c'), 0),
    r'$100\theta_{*}$': (1.04083, our('theta_MC'), 0), '$A_{s}$': (2.100, our('A_s'), 0),
    '$n_{s}$': (0.9649, our('n_s'), 0)}


def elias(n):
    """the length of a whole number n >= 1 in Elias's delta code."""
    digits = n.bit_length()
    return digits - 1 + 2*(digits.bit_length() - 1) + 1


left = theirs = in_code = on_grid = holds = worst = 0
for name, (x, y, own_error) in PUBLISHED.items():
    b = next(price for row_name, price in held if row_name.startswith(name))
    s = (180 if name in (r'$\gamma$', r'$\delta$') else x)/2/2**b
    n, k = round(x/2/s), round((x - y)/2/s)
    g = n - round(y/2/s)
    holds += b
    left += L2(max(1, abs(y - x)/s, own_error/s))
    theirs += elias(n)
    in_code += elias(2*abs(k) + (k <= 0))
    on_grid += elias(2*abs(g) + (g <= 0))
    worst = max(worst, abs(2*s*n - x)/s, abs(y + 2*s*k - x)/s)
row('bits-rules', 'bits that the constants hold', '247.2', holds)
row('bits-rules', 'bits returned of them', '223', B_HOLD - left)
row('bits-rules', "with the proton's mass", '252', B_HOLD - left + float(macros(PAPER)['BitsMpmeExcess']))
for at in ('L sec:assumed', 'description-length'):
    row(at, 'bits of the constants not returned', '24', left)
    row(at, 'both parts, ours', '36', B_IN + left)
    row(at, 'both parts in the code, the standard theories', '431', B_REF - B_HOLD + theirs)
    row(at, 'both parts in the code, ours', '94', B_IN + in_code)
row('description-length', 'both parts, shorter by', '234', B_REF - B_IN - left)
row('description-length', 'the constants in the code, the standard theories', '408', theirs)
row('description-length', 'the constants in the code, ours, on the grid from zero', '85', on_grid)
row('description-length', 'the constants in the code', '29', len(PUBLISHED))
row('L sec:assumed', 'both parts, the ratio', '7.5', B_REF/(B_IN + left))
row('L sec:assumed', 'both parts in the code, the ratio', '4.6', (B_REF - B_HOLD + theirs)/(B_IN + in_code))
bound('description-length', 'the receiver\'s largest error, in sigma', '1', worst)
row('description-length', 'the constants in the code, ours', '82', in_code)
row('description-length', 'against their first part alone, shorter by', '176', B_REF - B_IN - in_code)
# the last column of the table of every step, what each would cost as an assumption
as_assumptions = sum(b for _, b in table_rows(PAPER/'figures'/'tab_s_inputs.tex', 3, macros(PAPER)))
row('tab_s_inputs', 'the last column', '284.88', as_assumptions)
for at in ('L sec:assumed', 'bits-rules'):
    row(at, 'the prices of all steps', '285', as_assumptions)
row('L sec:assumed', 'what the standard theories state', '22.7', B_REF - B_HOLD)
row('L sec:assumed', 'their price over ours, about', '20', B_REF/B_IN, within=3.5)
# the strength of light and its alternatives
R = c.REC
root = sum(n*sqrt(k) for n, k in R)
K = sum(n*k for n, k in R)
al = lambda x: c.N_REGISTER/x
mp = lambda k: (9*k/67)**2
row('bits-rules', '1/alpha without the three commutators', '141.6', al(root - 3*sqrt(6)))
row('bits-rules', 'm_p/m_e then', '1635', mp(K - 18))
row('bits-rules', "with the odd products' weight", '138.9', al(root - 3),
    note="the three odd products of the qubits' letters take the commutators' six ways")
row('bits-rules', 'm_p/m_e then', '1802', mp(K - 3), note='the same')
for at, n, t, x in (('bits-rules', 'ways of the muon', '177', (891/67)**2),
                    ('bits-rules', 'of the tau', '2787', (3537/67)**2),
                    ('bits-rules', 'one family more (MeV)', '1.1', (97/67)**2*ME),
                    ('bits-rules', 'three loops with a network each', '4999', 67 + 963 + 3969),
                    ('bits-rules', 'masses smaller by', '4489', 67**2),
                    ('bits-rules', "the insertion's eight ways", '70', (67/8)**2),
                    ('bits-rules', 'Lambda larger by', '4489', 67**2)):
    row(at, n, t, x)
row('bits-rules', 'and', '891', 963 - 8*9)
row('bits-rules', 'and', '3537', 3969 - 16*27)


# the quarks, by the texture with one factor changed
def mix(x=-1.0, first=1.0):
    B = np.array(c.texture(x)[1])
    Mu, Md = map(np.array, c.texture(0.0))
    f = np.array([[1, first, 1], [first, 1, 1], [1, 1, 1]])
    Md, B = Md*f, B*f
    d, _ = c.by_size(Md)
    u_, Uu = c.by_size(Mu)
    g = lambda y: np.log(c.by_size(B*np.outer(np.exp(y), np.exp(y)))[0]/d)
    n = np.exp(fsolve(g, [-0.05, 0, 0], xtol=1e-10))
    return u_, d, abs(Uu.conj().T@c.by_size(B*np.outer(n, n))[1]), Mu


warnings.simplefilter('ignore')
u0, d0, V0, M0 = mix()
vus = V0[0, 1]
MD = 6.36/d0[0]
b1 = mix(x=-8/9)[2][0, 1]
b2 = mix(first=1/sqrt(2))[2][0, 1]
m0, e0 = D['Vus'][2:4]
row('bits-rules', '|V_us|, no color where the ring is closed', '0.2255', b1)
row('bits-rules', '|V_us|, the records counted by states, errors low', '62', (m0 - b2)/e0)
row('counting-by-idea', 'the up quark of the first generation alone (MeV)', '9.7', abs(M0[0, 0])*MD)
row('counting-by-idea', 'ours', '2.9', u0[0]*MD)
own = dict(w.own)


def lists(o, latest):
    ch, co = (dict(C.LATEST), list(C.LATEST_CORR)) if latest else (None, None)
    ap = ['MZ', 'v', 'MH', 'dmd', 'dms', 'epsK'] + (['dhad'] if latest else [])
    x = C.chi2_of(o, ch, co, tuple(k for k in D if k not in C.COUNTED or k in ap))
    return x['chi2'], x['n']


def alternative(x):
    """our values with the closed ring's balance x in the mixing's texture, by the whole program"""
    R0 = c.quark_ratios
    def ratios(top_scale=1.0, **k):
        Mu, Md = map(np.array, c.texture(0.0, **k))
        T_ = np.diag([1, 1, sqrt(top_scale)])
        d, _ = c.by_size(Md)
        u_, Uu = c.by_size(T_@Mu@T_)
        B = np.array(c.texture(x, **k)[1])
        n = np.exp(fsolve(lambda y: np.log(c.by_size(B*np.outer(np.exp(y), np.exp(y)))[0]/d), [-0.05, 0, 0],
                          xtol=1e-13))
        return u_, d, Uu.conj().T@c.by_size(B*np.outer(n, n))[1]
    c.quark_ratios = ratios
    try:
        return C.center_of(c.Point())
    finally:
        c.quark_ratios = R0


A, B_ = lists(alternative(-1.0), 0), lists(alternative(-1.0), 1)
Q0, Q1 = lists(alternative(-8/9), 0), lists(alternative(-8/9), 1)
row('bits-rules', 'chi-squared lower with the published averages', '2.9', A[0] - Q0[0])
row('bits-rules', 'higher with the latest', '0.4', Q1[0] - B_[0])
# the densities with other closings
E0 = dict(w.END)
mX = E0['mX']
ob0, rt = w.sky.ob, w.sky.ratio


def om(H, units):
    L = lambda h: exp(0.75*sqrt(h/c.MP_OVER_MA))
    return ob0*units/12*(H/E0['H'])**1.5*L(H)/L(E0['H'])


hz = lambda c_: exp(brentq(lambda x: log(4*pi) - 2*x - 2*pi*mX/exp(x) - log(c_), log(mX*0.05), log(mX*2)))
T36 = 'tab_alternatives'
for n, t, x in (('one closing in all', '0.0017', om(hz(1), 1)),
                ('both spins at a closing', '0.0217', om(hz(6), 12)),
                ('each bit at every placement', '0.0198', om(hz(1), 12)),
                ('five independent states', '0.0090', om(hz(5), 5)), ('six', '0.0109', om(hz(6), 6))):
    row(T36, 'omega_b, ' + n, t, x, unit=2e-4 if t == '0.0017' else None)
# A_s with another zero
J = 4*pi*12**8


def rip(k=1.0, y=None):
    q = c.Perturbations.__new__(c.Perturbations)
    q.jend = k*J
    q.He = c.END['H']/c.MP_OVER_MA
    T = c.END['T']/c.MP_OVER_MA
    if y is None:
        at = lambda: q.N1
    else:
        at = lambda: brentq(lambda N: q.s.sol(N)[1]**2/3 - 2/3, q.N1 - 0.03, q.N1 - 1e-6) + y
    f = lambda h: (q.background(h), exp(q.s.sol(at())[2]) - q.He)[1]
    q.H0 = brentq(f, 0.9*q.He, 2.5*q.He, xtol=1e-15, rtol=1e-9)
    f(q.H0)
    q.T = T*exp(at() - q.N1)
    return q.spectrum(C.PIVOT)['A']*1e9


A0 = rip()
row(T36, 'A_s before the 0.4%, ours', '2.142', A0/c.KNOWN)
for n, t, k in (('unlike pairs of ways', '2.105', 36/35), ('a source spread through the relic', '2.98', 0.5),
                ("the relic's own three ticks (1e-5)", '9', 3/J)):
    row(T36, 'A_s, ' + n, t, A0*k**(-0.5)*(1e-4 if t == '9' else 1) if k < 1e-3 else rip(k))
for n, t, y in (('where the expansion stops accelerating', '2.116', 0.0),
                ('where light ceases to leave', '2.131', 0.005)):
    row(T36, 'A_s, an end ' + n, t, rip(1.0, y)/c.KNOWN)
row(T36, 'Lambda with unlike pairs alone, % larger', '1.5', 100*(67/66 - 1))
# credits and prices
cr = lambda s, d=0.0: -L2(2*max(s, abs(d)))
row('bits-rules', "G from color, bits", '2.97', cr(0.049, 0.064), unit=0.03)
row('bits-rules', 'm_p/m_e, bits', '34.74', cr(3.2e-8/1836.15, w.own['mp']/1836.152673426 - 1), unit=0.05)
row('bits-rules', 'less what lattice QCD gives', '29.19', 34.74 - 5.55)
row('bits-rules', 'the strong phase', '1.58', L2(3))
row('bits-rules', 'one alternative more', '0.58', L2(1.5))
# the hadrons' share of the running
bmw = 4*pi*a0*(412.6 + 530.7)*1e-4*1e5
m1, e1, m2, e2 = 871.7, 3.3, 865.0, 4.9
W = 1/e1**2 + 1/e2**2
mm = (m1/e1**2 + m2/e2**2)/W
sc = max(1, abs(m1 - m2)/hypot(e1, e2))
row('reading-nested', 'BMW at 10 GeV^2', '865.0', bmw)
row('reading-nested', 'the mean', '869.6', mm)
row('reading-nested', 'its error', '3.1', W**(-0.5)*sc, unit=0.2)
row('bits-rules', 'the first above the second, %', '0.8', 100*(m1/bmw - 1))
row('bits-rules', 'the same, sigma', '1.1', (m1 - bmw)/hypot(e1, e2))
row('bits-rules', 'the step to the mean (1e-5)', '-2.1', mm - m1)
row('bits-rules', 'the parts add up to', '2785', 846.4 + 3.2 + 1.0 - 0.2 - 2.1 + 1930.4 + 1.8 + 4.5)
row('bits-rules', 'our share', '0.02785', w.own['dhad'])
row('bits-rules', 'above the data, errors', '5.5', (w.own['dhad'] - 0.027576)/5e-5)
row('bits-rules', 'the same, %', '1.0', 100*(w.own['dhad']/0.027576 - 1))
S3 = [s for r_ in range(4) for s in combinations(range(3), r_)]
good = [(q, l) for q in S3 for l in S3 if len(q) == len(l)]
row('input-budget', 'sets of kinds', '64', len(S3)**2)
row('input-budget', 'free of anomalies', '20', len(good))
row('cosmology-account', "the angle's power of the temperature", '0.32',
    log(w.sky.look(w.T*1.001)['theta']/w.sky.look(w.T)['theta'])/log(1.001))
# the date: the angle needs it most precisely, by Planck's error and our own; then the ratio of the two sides
power = log(w.sky.look(w.T*1.001)['theta']/w.sky.look(w.T)['theta'])/log(1.001)
date = -L2(2*hypot(0.00031, 0.00019)/1.0411/power)
row('cosmology-account', 'the date, bits', '9', date)
for at in ('L sec:assumed', 'cosmology-account'):
    row(at, 'the ratio with the date and the signs, about', '13', (B_REF + date + 2)/(B_IN + date + 1))
row('cosmology-account', 'with the signs alone', '21.5', (B_REF + 2)/(B_IN + 1))
row('bits-rules', 'one sentence for both', '3.32', L2(5) + 1)
row('bits-rules', "the electron's ways", '67', c.LEPTON[0])
row('bits-rules', 'a muon as often as an electron', '207', (963/67)**2)
row('bits-rules', 'six answers', '2.58', L2(6))
x_ = 1 - exp(-a0)
pr_ = lambda z: (1 - z**3)*(1 - z**3 - z*z*(1 - z)/3)
row('tab_alternatives', 'light at a slot swap by swap: m_p/m_e off, errors', '8e3',
    (pr_(x_)/pr_(a0) - 1)/(3.2e-8/1836.15))
nu_ = (0.6*2 + 0.4*6)/(0.6*2 + 0.4*3)
row('first-web-uniform', 'triangles of a random cubic network', '1.33', 2**3/6)
row('first-web-uniform', 'its distances, 1/ln nu', '2.47', 1/log(nu_))
row('first-web-uniform', 'open ends of an even pairing', '3e61', sqrt(2*2.0**c.LOG2_NT))
close()
