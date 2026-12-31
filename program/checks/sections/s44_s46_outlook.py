"""Sec. S44 Outlook, S45 Formalization, S46 Reproduction: the other programs' numbers, the counts that the Lean
file proves, and what a measured source moves.
"""
import itertools
from math import exp, log, pi, sqrt

import numpy as np
from scipy.optimize import brentq

from ledger import between, close, row
from ours import World
import chain_theory
from comparison import compare


w = World()
c, C = w.chain, w.C
D, own = C.DATA, w.own
g = w.GEV
iA = 1/c.ALPHA
me = g
# Sec. S44 (Outlook): the tables of the other programs
row('near-programs', 'M_W of minimal SU(5), % high', '5', 100*(84.36/80.3626 - 1))
row('near-programs', 'M_Z, % high', '4', 100*(94.91/91.1879 - 1))
row('near-programs', 'the top in 2018, % high, from', '3', 100*(178/172.36 - 1))
row('near-programs', 'to', '6', 100*(182/172.36 - 1))
row('near-programs', 'alpha_s of supersymmetric unification, sigma', '3.1', (0.11851 - 0.117)/0.00049)
for t, k, d in (('0.6', 'ainv', None), ('0.5', 'mu', None), ('0.4', 'mp', None)):
    row('near-programs', 'pull of ' + k, t, (own[k] - D[k][2])/D[k][3])
row('near-programs', 'the rotation, from', '2.7', 0.2/0.073)
row('near-programs', 'to', '4.9', 0.277/0.057)
row('near-programs', 'the sum of the masses (meV)', '59.3', sum(w.p.nu['m'])*g*1e12)
row('near-programs', 'm_bb (meV)', '2.57', w.p.nu['bb']*g*1e12)
row('near-programs', 'delta', '264', own['delta'])
P = 'tab_problems'
am = 116592260
row(P, "the muon's moment with our proton", '13', (am - 116592071.5)/14.5)
row(P, 'with a measured hadron', '2.7', (116592071.5 - 116592033)/14.5)
row(P, 'the two exponents alike within, %', '7', 100*(18*pi/53 - 1))


# Sec. XLIII (Predictions) of the paper: digits beyond today's measurements
V = 'L sec:predictions'
row(V, '1/alpha(0)', '137.035999189566', iA)
row(V, 'm_p/m_e', '1836.152673436940', c.PROTON)
row(V, 'm_mu/m_e', '206.7682849', own['mu'])
hbar_c, m_e_kg = 1.0545718176461565e-34*299792458, 9.1093837139e-31
row(V, 'G (1e-11 SI)', '6.674339121', 1e11*exp(35 - (1 - c.ALPHA**3)**2*iA)/(4*log(2))*hbar_c/m_e_kg**2, within=4)


def magnetic_moment(alpha, fifth=5.88):
    """a_e of quantum electrodynamics (arXiv:1712.06060 and the tenth order of arXiv:2404.00649 and 2412.06473), with
    the heavier leptons, 2.748e-12, the hadrons, 1.693e-12, and the weak force, 0.031e-12."""
    x = alpha/pi
    loops = (0.5, -0.32847896557919378, 1.181241456587, -1.9122457649264, fifth)
    return sum(a*x**(n + 1) for n, a in enumerate(loops)) + 4.472e-12


row(V, 'the electron\'s magnetic moment (1e-3)', '1.15965218034', 1e3*magnetic_moment(c.ALPHA), within=2)
row(V, '1/alpha from the measured moment, tenth order as in 2018', '137.035999166', iA*(1 + (
    magnetic_moment(c.ALPHA, 6.737) - 1.15965218059e-3)/1.15965218059e-3))
row(V, 'as since computed', '137.0359991595', iA*(1 + (magnetic_moment(c.ALPHA) - 1.15965218059e-3)/1.15965218059e-3),
    within=2)
for name, x, printed in (('ours', c.ALPHA, ('1.5', '1.9')), ('rubidium', 1/137.035999206, ('2.6', '3.0')),
                         ('cesium', 1/137.035999046, ('7.8', '7.4'))):
    for fifth, number in zip((6.737, 5.88), printed):
        row('muon-remainders', f'the measured moment beside the theory at the alpha of {name}, A5 = {fifth}, errors', number,
            abs(1.15965218059e-3 - magnetic_moment(x, fifth))/1.3e-13, within=2)


# Sec. S45 (Formalization): exact counts
def contact(lo, empty):
    n = 0
    for d in (2, 3, 4):
        for r in range(lo, d + 1):
            for m in (1, 2, 3):
                for s in itertools.combinations_with_replacement(range(lo, d + 1), m):
                    t = [max(0, r + x - d) for x in s]
                    n += sum(t) == r and (min(t) == 0) == empty
    return n


row('lean-results', 'solutions of the contact condition, ranks from one', '19', contact(1, False))
row('lean-results', "with the theory's ranks", '11', contact(2, False))
row('lean-results', 'ordered fillings of the core', '3375', 15**3)
row('lean-results', 'fillings of the core', '27', 3**3)
row('lean-results', 'interpretations', '125', 5**3)
b2 = lambda k: ((36**3 - k)/67)**2*me/246.21965 - 1
lo_hi = lambda at, n, x, a, b: between(at, n, a, b, x)
at = 'lean-results'
lo_hi(at, "the proton's bare count, parts per million", 1e6*((2871/67)**2/D['mp'][2] - 1), '18.3', '18.5')
lo_hi(at, "the muon's, %", 100*(1 - (963/67)**2/D['mu'][2]), '0.087', '0.088')
for k, a, b in ((16, '0.56', '0.57'), (3, '0.62', '0.63'), (11, '0.59', '0.60')):
    lo_hi(at, 'v by the unit 36^3 - %d, %%'%k, 100*b2(k), a, b)
lo_hi('lean-results', '1/alpha against CODATA, errors', (iA - 137.035999177)/2.1e-8, '0.5', '0.7')
lo_hi('lean-results', 'm_p/m_e against CODATA, errors', (own['mp'] - 1836.152673426)/3.2e-8, '0.3', '0.4')
lo_hi('lean-results', '1/alpha, its last digits (1e-12)', (iA - 137.035999189)*1e12, '565', '575')
lo_hi('lean-results', 'm_p/m_e, its last digits (1e-10)', (c.PROTON - 1836.152673)*1e10, '4365', '4375')
u, d = [c.by_size(np.array(x))[0] for x in c.texture(0.0)]
q = dict(sd=d[1]/d[0], bs=d[2]/d[1], cs=u[1]/d[1], ud=u[0]/d[0])
r = {'19.80': q['sd'], '54.04': q['bs'], '11.78': q['cs'], '0.456': q['ud']}
for t, x in r.items():
    row('lean-results', "the quarks' ratios with the weight g of a step", t, x)
M0 = [np.array(x) for x in c.texture(0.0)]


def free(s):
    k = np.array([[1, s, 1], [s, 1, s], [1, s, 1]])
    u, d = [c.by_size(x*k)[0] for x in M0]
    return u, d


s = brentq(lambda s: (lambda z: z[1][1]/z[1][0])(free(s)) - 19.91, 0.97, 1.03)
u_, d_ = free(s)
row('lean-results', 'with g = 1, where m_s/m_d is 19.91', '11.78', u_[1]/d_[1],
    note="one step's weight of %.4f" % (1/s))
e = c.ring_closed()
lam = 1.0
U, V_, X_ = np.array([0, 1, 1.0]), np.array([1, 1, 3.0]), np.array([1, 1, 0.0])
mm = np.outer(U, U) + e*(np.exp(2j*pi/3)*np.outer(V_, V_) + np.outer(X_, X_)/8)
row('lean-results', 'm1 m2 m3 over kappa^2 (9/8)', '9', 8*abs(np.linalg.det(mm))/e**2, note='9/8')
Hm = mm.conj().T@mm
row('lean-results', 'm_beta^2 over m_bb^2 (230/19)', '230', 19*Hm[0, 0].real/abs(mm[0, 0])**2)
row('lean-results', 'sum rule without the closed state', '0.318', 1 - 2/3/(1 - 0.0232), unit=2e-3,
    note='|U_e1|^2 = 2/3')
row('lean-results', 'label triples of a ring', '729', 9**3)
row('lean-results', 'trivial ones', '81', 9**2)
row('lean-results', 'the others', '648', 729 - 81)
row('lean-results', 'G Lambda (1e-122)', '2.840139', c.G_LAMBDA*1e122)
row('lean-results', 'bits of the horizon', '407.534', c.LOG2_NT)
row('lean-results', 'm_X (1e12 GeV)', '9.822', w.END['mX']*w.Ma/1e12)
row('lean-limits', "the readout's dimension", '31104', c.N_REGISTER)
row('lean-results', "the records' ways", '319', c.SUM_K)
row('lean-results', "the nucleon's", '2871', c.NUCLEON)
row('lean-results', 'the register', '46656', 36**3)
# Sec. S46 (Reproduction): what the measured top moves
t = c.Point(top=172.594/g)
mh = t.Mh*g
row('sec:s-scripts', 'm_H with the direct top, errors', '34', (mh - 125.086)/0.0683, unit=2)
row('sec:s-scripts', 'the same, %', '1.8', 100*(mh/125.086 - 1))
de = c.Point(top=(172.594 + 0.579)/g).Mh*g - mh
row('sec:s-scripts', 'its uncertainty then, %', '1.0', 100*de/mh, unit=0.2, note='by 0.59 GeV of the top')
row('sec:s-scripts', 'the direct mass above ours (GeV)', '1.07', 172.594 - w.p.Mt*g)
row('sec:s-scripts', 'the same, %', '0.62', 100*(1 - w.p.Mt*g/172.594))
row('sec:s-scripts', 'values that move with higher orders only: 60 less 33 and 14', '13', 60 - 33 - 14)
row('sec:s-scripts', 'f_pi over m_N', '0.138', 0.2698/1.9552)
row('sec:s-scripts', 'the measured', '0.139', 130.46/938.918)
row('sec:s-scripts', 'the bit scale by light (1e18 GeV)', '7.33', w.Ma/1e18)
row('sec:s-scripts', 'by lattice QCD', '7.11', c.Point(scale='lattice').Ma*g/1e18)
Q = 1.2933325


def helium(dq, dtau):
    """the helium's share with the splitting larger by the share dq: freeze-out where the weak rate, 1/tau_n,
    meets the expansion, then decay to 200 s"""
    T = 0.75*(1 + dtau)**(1/3.0)
    n = 1/(1 + exp(Q*(1 + dq)/T))
    X = n*exp(-200/(879.4*(1 + dtau)))
    return 2*X


def tau_rel(dq):
    from scipy.integrate import quad
    f = lambda q: quad(lambda E: E*sqrt(E*E - 1)*(q - E)**2, 1, q)[0]
    return f(Q/0.510999)/f(Q*(1 + dq)/0.510999) - 1


y = helium(0.01, tau_rel(0.01))/helium(0, 0) - 1

# Sec. Experiment: how many of the tested values lie within one and two errors, and what the scatter alone would give
_, lines, _ = chain_theory.everything('latest')
first = [x for x in compare.of_list(lines, chain_theory.CONSTANTS) if x.tested]
both = first + [x for x in compare.of_list(lines, chain_theory.FOLLOW) if x.tested]
E = 'L sec:comparison'
for tested, n, spread, one, two in ((first, 27, '7', ('19', '70%'), ('26', '96%')),
                                    (both, 53, '10', ('40', '75%'), ('51', '96%'))):
    row(E, 'values that experiment tests', str(n), len(tested))
    row(E, 'the spread of chi-squared', spread, sqrt(2*len(tested)))
    for errors, (many, share) in ((1, one), (2, two)):
        k = compare.within(tested, errors)
        row(E, 'within %d' % errors, many, k)
        row(E, 'their share', share, k/len(tested))
close()
