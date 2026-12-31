"""Sec. S20, quarks: the two matrices, every other factor and phase that the text names, the fits of the phases,
and the comparison with the data.
"""
from math import asin, cos, degrees, pi, radians, sin, sqrt

import numpy as np
from scipy.optimize import brentq, minimize, minimize_scalar
from scipy.stats import chi2 as distribution

from matrix_runs import chain, Q20
from quark_matrices import five, G, LAST, latest, matrices, out, pull2, size_order, solve
from ledger import close, row
from ours import AINV, AL, base, C, GEV, MEV, our, OWN


# against both lists: [latest, published]
o = out()
f5, la = five(o, LAST), latest(o)
p = base()
RV = Q20['alternatives']
R = lambda k, **a: out(**a)[k]
more = lambda fun, own, **a: fun(out(**a)) - own
row('formula', 'the open color twice, m_b/m_s', '144', R('bs', td=(0, 1, 9), basis=-1), within=3)
row('formula', 'six colors beside each record, 1/alpha(0)', '22.8', AINV/6)
for l, pr in ((9/4, '0.32'), (2/3, '0.09'), (1, '0.15'), (sqrt(3), '0.256')):
    row('formula', '|V_us| with the label at %.3f'%l, pr, R('Vus', label=l))
row('formula', 'm_s/m_d with the label kept', '92', R('sd', label=2/3))
row('formula', 'answers', '0.984', 9/4*(7/16), within=1, note='63/64')
row('formula', 'latest data, label 1.494', '90', RV['1.494'][0], within=4)
row('formula', 'label 1.506, published', '22', RV['1.506'][1])
row('formula', 'label 1.506, latest', '153', RV['1.506'][0])
row('closure-first-power', 'one way more in each quark network, latest', '112', RV['one way more'][0])
row('against-data', 'the ways weigh 6.08, latest', '105', RV['6.08'][0] + Q20['ours'][0], note='the total')
row('formula', 'm_c/m_s with sqrt(8/9)', '11.54', R('cs', string=sqrt(8/9)))
row('formula', 'errors', '-6.2', (R('cs', string=sqrt(8/9)) - 11.739)/0.0314)
row('formula', 'with no share', '11.30', R('cs', string=1))
row('formula', 'the top without its share, m_t/m_b', '129', R('tb', share_top=1))
X = matrices()
X[1][2, 2] *= 172/79
Y = abs(size_order(X[1])[1].conj().T@size_order(solve(X[0], X[2])[0])[1])
row('formula', '|V_cb| with the entry as it is', '0.052', Y[1, 2])
q = p.q
f = lambda m: 404.13e3/MEV*(4/9)**2*p.conv*q.carry(chain.PROTON, m, 5)*1.002 - m
row('formula', 'the top with its string closed, GeV', '37', brentq(f, 10e3/MEV, 90e3/MEV)*GEV, within=2,
    note='running mass')
row('formula', '319 ways alike, 1/alpha', '97.5', 31104/319)
row('formula', 'share 151/319, m_c/m_s', '12.13', R('cs', share=151/319))
Md, Mu, B = matrices()
for l, n, v, pr in (('formula', 'M_d 12', Md[0, 1], '0.1967'), ('formula', 'M_d 23', Md[1, 2], '2.8059'),
                    ('formula', 'M_d 33', Md[2, 2], '47.045'), ('formula', 'M_u 11', Mu[0, 0].real, '0.0672'),
                    ('formula', 'M_u 12', abs(Mu[0, 1]), '0.9453'),
                    ('formula', 'M_u 22', Mu[1, 1].real, '11.771'),
                    ('formula', 'M_u 23', abs(Mu[1, 2]), '66.059'),
                    ('formula', 'M_u 33', Mu[2, 2].real, '2803.5')):
    row(l, n, pr, v)
ed, eu = size_order(Md)[0], size_order(Mu)[0]
for v, pr in zip(list(ed) + list(eu), ('-0.04412', '0.8738', '47.215', '-0.0201', '10.30', '2805.1')):
    row('formula', 'eigenvalue', pr, v)
for v, pr in ((6/G**2, '5.975'), (8/9/G**2, '0.885'), (Mu[1, 1].real*Mu[2, 2].real/abs(Mu[1, 2])**2, '7.563')):
    row('formula', 'balance', pr, v)
s = abs(Mu[0, 1])**2/(Mu[1, 1].real - abs(Mu[1, 2])**2/Mu[2, 2].real)
row('formula', 'the step and back', '0.0875', s)


def ud(x=1, y=1):
    M = Mu.copy()
    M[0, 0] *= x
    M[0, 1] *= y
    M[1, 0] *= y
    return abs(size_order(M)[0][0]/ed[0])


row('formula', '1% more in the entry, %', '-3.3', 100*(ud(1.01)/ud() - 1))
row('formula', '1% more in the step, %', '8.7', 100*(ud(1, 1.01)/ud() - 1))
g = G**2
row('formula', 'first order', '0.436', 79/172*(9/4)**4*(9/8*g/(1 - 32/243*g) - 1)/(27/4*g/(1 - g/6)))
row('formula', 'exact', '0.4557', ud())
a = matrices(S=(67, 963, 3969))
row('formula', "with the leptons' ways", '0.453', abs(size_order(a[1])[0][0]/size_order(a[0])[0][0]))
row('formula', 'm_u/m_d that m_s/m_ud asks for', '0.456', 2*o['sd']/27.21 - 1)
row('formula', 'error', '0.004', 2*o['sd']/27.21**2*0.08)
for n, v, pr in ((1, 2.25, '2.250'), (2, 5.0625, '5.063'), (3, 11.390625, '11.391')):
    row('factors', '(9/4)^%d'%n, pr, (9/4)**n)
k = 11.771
row('factors', 'a carried link once', '2.3', k*(4/9)**2)
row('factors', 'kept', '0.02', k*(4/9)**8, within=0.6)
row('factors', 'not met', '0.46', k*(4/9)**4)
row('factors', "the leg's once", '5.2', k*4/9)
row('factors', "the top's string once", '26', 59.41*4/9)
row('factors', 'a share for each measurement', '5.4', k*79/172)
row('factors', "the label's mean 7/16, step stronger, %", '0.8', 100*(sqrt(64/63) - 1))
row('factors', 'latest data', '70', RV['7/16, the down members'][0])
row('factors', 'nine finds, |V_us|', '0.263', R('Vus', w=(9, 3, 1)))
row('factors', 'over the whole network', '0.4464', 2057/4608)
row('factors', 'm_c/m_s with 7/16', '12.5', o['cs']*(16/7/(9/4))**4)
lab = lambda x: more(latest, la, label=1/sqrt(x))
row('factors', 'a value near 0.4425', '55', RV['0.4425'][0])
l_ = Q20['label']['latest']
row('factors', "the label's chance, set free", '0.4449', 4/9/(1 + l_[0])**2)
row('factors', 'error', '0.0003', 8/9*l_[1])
row('one-trace', '|V_cb| with the finds recorded', '0.065', R('Vcb', phase=(90, 90)))
A, D = solve(Md, B)
row('one-trace', 'the norm', '0.941', D[0])
row('one-trace', '(1 + s1^2/m_d)^-1/2', '0.941', 1/sqrt(1 + (85/1125)**2/abs(ed[0])))
row('one-trace', "|V_us| of the 0's basis", '0.236', R('Vus', basis_counts=True))
row('one-trace', 'the first measurement records its color', '0.145', R('Vus', w=(2, 3, 1)))
row('one-trace', '6 of the 18 pairs', '0.106', R('Vus', w=(2/3, 3, 1)))
row('one-trace', 'planes hold the colors', '0.230', R('Vus', down=sqrt(12/5)))
W2 = sqrt(4*pi/48.952)
x = 1/sqrt(2*OWN['s2_Ma'])
row('between-bodies', 'with g_2 at each step', '0.092', R('Vus', exchange=W2/sqrt(6)))
row('between-bodies', 'one end dressed', '0.234', R('Vus', exchange=x/sqrt(6)))
row('between-bodies', 'two', '0.245', R('Vus', exchange=x*x/sqrt(6)))
row('between-bodies', 'the four labels kept, m_s/m_d', '2.3', R('sd', exchange=sqrt(4/6)))
row('between-bodies', 'the weight of the turn', '0.98', o['sd']/20.156)
for t, l, pr in ((-8/9, 'spectrum-basis', '0.2255'), (-2/3, 'spectrum-basis', '0.2280')):
    row(l, '|V_us| with a balance of %.3f'%t, pr, R('Vus', basis=t))
row('spectrum-basis', 'at -8/9, published', '-2.9', RV['-8/9'][1])
row('spectrum-basis', 'at -8/9, latest', '0.4', RV['-8/9'][0])
row('spectrum-basis', '-1/9 in the masses too, latest', '73', RV['-1/9 and -8/9'][0])
row('spectrum-basis', '-1/9 in the masses, latest', '68', RV['-1/9 in the masses'][0])
row('spectrum-basis', 'at 0, the twelve, more than', '190', latest(out(basis_counts=True)), within=30)
for (i, j), pr in (((0, 0), '-0.0050533'), ((0, 1), '0.1856338'), ((1, 1), '1.0061132'), ((1, 2), '2.8144472'),
                   ((2, 2), '47.0437401')):
    row('spectrum-basis', 'solved matrix %d%d'%(i + 1, j + 1), pr, A[i, j], within=3)
u = out(scale=1.0)
row('spectrum-basis', '|V_us|', '0.2243', u['Vus'])
row('spectrum-basis', '|V_cb|', '0.04186', u['Vcb'])
row('spectrum-basis', 'phi_3', '63.85', u['p3'])
u = out(scale=1.0, basis_counts=True)
row('spectrum-basis', 'own basis |V_us|', '0.2361', u['Vus'])
row('spectrum-basis', '|V_cb|', '0.04168', u['Vcb'])
row('spectrum-basis', 'phi_3', '65.02', u['p3'])
for n, v, pr in (('22', A[1, 1]/Md[1, 1], '0.61'), ('12', A[0, 1]/Md[0, 1], '-5.63'),
                 ('23', A[1, 2]/Md[1, 2], '0.30'), ('33', A[2, 2]/Md[2, 2], '-0.002')):
    row('spectrum-basis', 'change of ' + n + ', %', pr, 100*(v - 1))
row('spectrum-basis', 'the readout in both, m_s/m_d', '17.6', R('sd', td=(-1, 1, 3)))
row('spectrum-basis', '|V_us|', '0.235', R('Vus', td=(-1, 1, 3), basis_counts=True))
V = o['V']
row('spectrum-basis', 'D left in the vertex', '0.89', sum(abs(V[0])**2*D**2))
row('phases', 'the up quark without its step', '3.3', Mu[0, 0].real/abs(eu[0]))
row('phases', 'MeV', '9.7', Mu[0, 0].real*144.0706)
row('phases', 'MeV, down', '6.4', o['md'])
row('phases', 'the step at 8/9, m_u/m_d at most', '0.04', R('ud', size=(sqrt(3)*8/9, sqrt(3))), within=1.5)
om = np.exp(2j*pi/3)
z = (1 + np.exp(1j*pi/3))*(1 + (8*om + 1)/9)
row('phases', 'the label turns on an open ring only, |V_us|', '0.208',
    R('Vus', phase=(degrees(np.angle(z)), 30), size=(abs(z), sqrt(3))), within=0.6)
row('phases', 'the qubit ends alone', '10.9', R('cs', share=73/172))
row('phases', 'all records', '25.6', R('cs', share=1))
row('phases', 'the down members reversed', '56', o['cs']*(172/79)**2)
T = np.triu(Mu) + np.triu(Mu, 1).T
row('phases', 'the symmetric matrix, times', '7.3', np.linalg.svd(T, compute_uv=False)[-1]/abs(eu[0]))
row('phases', 'its angle', '177', abs(degrees(np.angle(-np.linalg.det(T)*1))), within=1.0)
for l, ph, k, pr in (('phases', (60, 0), 'Vus', '0.178'), ('phases', (0, 0), 'Vus', '0.115'),
                     ('phases', (30, 30), 'Vus', '0.135'), ('phases', (30, -30), 'Vus', '0.135'),
                     ('phases', (30, -30), 'p3', '129'), ('phases', (120, 60), 'Vus', '0.262'),
                     ('phases', (120, 60), 'p3', '41'), ('phases', (0, -60), 'Vus', '0.116'),
                     ('phases', (90, 90), 'Vcb', '0.065')):
    row(l, '%s at the phases %s'%(k, ph), pr, R(k, phase=ph))
row('phases', 'the second sign, the twelve', '5.6', more(latest, la, phase=(90, -30)), within=1)
F = lambda ph: five(out(phase=ph), LAST)
row('phases', 'steps of 135, 90, 135: the five', '1600', F((67.5, 22.5)), within=50)
row('phases', 'ours, the five', '0.6', f5)
for l, ph, pr in (('phases', (30, -30), '11000'), ('phases', (0, -60), '22000'), ('phases', (180, 60), '12000'),
                  ('phases', (45, 15), '6500'), ('phases', (0, 0), '22000')):
    row(l, 'the five at the phases %s'%(ph,), pr, F(ph), within=510)
row('phases', 'one phase at both steps, at best', '950', min(F((x, x)) for x in np.linspace(80, 100, 81)),
    within=6)


def fit(fun, x0, s=1.0):
    r = minimize(fun, x0, method='Nelder-Mead', options=dict(xatol=1e-5, fatol=1e-7))
    H = np.array([[fun(r.x + np.array([i*0.15, j*0.15])) for j in (-1, 0, 1)] for i in (-1, 0, 1)])
    a, b, d = (H[2, 1] + H[0, 1] - 2*H[1, 1])/0.045, (H[1, 2] + H[1, 0] - 2*H[1, 1])/0.045, (H[2, 2]
            + H[0, 0] - H[2, 0] - H[0, 2])/0.18
    K = np.linalg.inv(np.array([[a, d], [d, b]]))
    return r.x, np.sqrt(np.diag(K)), sum(r.x), sqrt(K.sum()), r.fun


x, e, t, et, m1 = fit(F, (90, 30))
for v, pr in ((x[0], '90.1'), (e[0], '0.6'), (x[1], '30.6'), (e[1], '2.4'), (t, '120.8'), (et, '2.4')):
    row('phases', 'both phases free', pr, v, within=1.1)
x2, e2, t2, et2, m2 = fit(F, (90, -26))
row('phases', 'second solution', '-30', x2[1])
row('phases', 'its sum', '61', t2)
row('phases', 'higher by', '5', m2 - m1)
row('phases', 'its sin 2 phi_1', '0.746', R('s2', phase=tuple(x2)))
row('phases', 'ours', '0.726', o['s2'])
F7 = lambda ph: (lambda u: five(u, LAST) + ((u['tdts'] - 0.2070)/0.0032)**2
                 + ((u['p2'] - 85.5)/(11.81 if u['p2'] > 85.5 else 4.73))**2)(out(phase=ph))
x, e, t, et, _ = fit(F7, (90, 30))
row('phases', 'the sum by seven', '120.8', t, within=2)
row('phases', 'its error', '2.4', et, within=2)
row('phases', 'one order alone, the down members', '0.206', abs(size_order(A)[1][0, 1]))
row('phases', 'the up members', '0.092', abs(size_order(Mu)[1][1, 0]))
# the data
D_ = C.DATA
pull = lambda k, v: (v - D_[k][2])/D_[k][3]
s_ud, u_ = (our('m_s/m_ud') - 27.287)/0.0386, (o['ud'] - 0.4773)/0.0149
row('against-data', 'm_s/m_ud below, errors', '1.7', -s_ud)
row('against-data', 'with m_u/m_d', '5.2', s_ud**2 + u_**2, within=1)
row('against-data', 'm_u/m_d, errors', '1.5', -u_)
row('against-data', 'm_u/m_d, %', '4.9', 100*(0.4773/0.4550 - 1), within=1.1)
tot = latest(o)
row('against-data', 'the twelve', '8.1', tot)
row('against-data', 'phi_2', '0.4', ((o['p2'] - 85.5)/11.81)**2)
row('against-data', 'sin 2 phi_1', '0.4', ((o['s2'] - 0.719516)/0.0114)**2)
row('against-data', 'm_u/m_d', '2.2', u_**2)
row('against-data', 'm_s/m_ud', '2.9', s_ud**2)
two_ = (o['cs'] - 11.739)/0.0314, (o['bs'] - 53.92)/0.12
row('against-data', 'm_b/m_s and m_c/m_s', '1.5', (two_[0]**2 + two_[1]**2 - 0.8*two_[0]*two_[1])/(1 - 0.16),
    note='their errors correlated at 0.40')
row('against-data', 'm_b/m_c at 2 GeV', '4.595', our('m_b/m_s')/our('m_c/m_s'))
row('against-data', 'errors', '0.7', (4.5948 - 4.586)/0.012)
row('against-data', 'errors, listing', '1.8', (4.5948 - 4.582)/0.007)
row('against-data', 'over the semileptonic', '2.0', (o['Vus'] - 0.2233)/0.0005)
row('against-data', 'under the leptonic', '-1.7', (o['Vus'] - 0.2250)/0.0004)
row('against-data', 'phi_2', '92.85', o['p2'])
row('against-data', 'errors by its ranges', '2.0', pull2(o['p2']))
row('against-data', 'by the 1 sigma error', '2.4', (o['p2'] - 83.794)/3.69, within=0.6)
row('against-data', 'phi_2, errors', '0.6', (o['p2'] - 85.5)/11.81)
b1 = degrees(asin(0.7101))/2
row('against-data', 'the averages of the angles add to', '169.7', b1 + 83.794 + 63.239)
b2 = degrees(asin(0.719516))/2
row('against-data', 'the direct angles add to', '171.7', b2 + 85.5 + 63.239)
row('against-data', 'unitary phi_2', '93.8', 180 - b2 - 63.239)
row('against-data', 'phi_2 without the conventions', '0.8', (o['p2'] - 85.5)/9.2)
an = lambda x, y: ((sin(2*radians(x)) - 0.7101)/0.0142)**2 + pull2(180 - x - y)**2 + ((y - 63.239)/2.27)**2
row('against-data', 'on the averages, ours pays', '5.4', an(o['p1'], o['p3']))
al = lambda x, y: (((sin(2*radians(x)) - 0.719516)/0.0114)**2 + ((94.5 - x - y)/(11.81 if x + y < 94.5 else 4.73))**2
                   + ((y - 63.239)/2.27)**2)
row('against-data', 'ours pays', '0.8', al(o['p1'], o['p3']))
row('against-data', 'the best pays', '0.5', minimize(lambda z: al(*z), (23, 63), method='Nelder-Mead').fun)
row('against-data', 'on the averages, the best pays', '4.2', min(an(x, y) for x in np.arange(22, 25, 0.02)
                                                for y in np.arange(60, 69, 0.1)))
six = [(abs(V[0, 0]), 0.97387, 0.00060), (abs(V[1, 0]), 0.2262, 0.0035), (abs(V[1, 1]), 0.9781, 0.0103),
       (abs(V[2, 0]), 0.0086, 0.0002), (abs(V[2, 1]), 0.0415, 0.0009), (abs(V[2, 2]), 1.002, 0.024)]
pl = [(v - m)/e for v, m, e in six]
row('against-data', 'six further elements', '2.2', pl[0]**2 + (pl[1]**2
        + pl[2]**2 - 2*0.30*pl[1]*pl[2])/(1 - 0.30**2) + sum(x*x for x in pl[3:]),
    note='|V_cd| and |V_cs| with their published correlation, 0.30')
row('against-data', '|V_ud|', '1.1', pl[0])
row('against-data', '|V_td|', '-0.7', pl[3])
row('against-data', '|V_cs|', '-0.4', pl[2])
row('against-data', 'the latest of the decays', '1.0', (abs(V[0, 0]) - 0.9739)/0.0006)
row('against-data', 'the mean', '2.5', (abs(V[0, 0]) - 0.97383)/0.00027)
row('against-data', 'the wider', '1.3', (abs(V[0, 0]) - 0.97405)/0.00035)
for key, n, pr, er, gain, x0, k_ in (('label', "the label's 3/2", '-0.05', '0.04', '2.3', 0, 100),
                                     ('top', 'the 8/9', '-0.4', '0.3', '1.5', 0, 100),
                                     ('all', 'all four steps', '-0.04', '0.03', '2.5', 0, 100),
                                     ('down', 'the entry of the down members', '-0.2', '0.1', '2.2', 0, 100),
                                     ('phase', 'the phase of the first step', '0.4', '0.6', '0.4', 0, 100),
                                     ('x', "the down quark's balance", '-0.95', '0.07', '0.4', -1, 1)):
    v, e, g_ = Q20[key]['latest']
    row('against-data', 'set free: ' + n, pr, x0 + k_*v)
    row('against-data', 'its error', er, k_*e)
    row('against-data', 'the gain', gain, g_)
v, e, g_ = Q20['g = 1']['latest']
row('against-data', 'with g = 1, all four, %', '0.16', 100*v)
row('against-data', 'its error', '0.03', 100*e)
row('against-data', 'in errors, more than', '5', v/e, within=0.8)
row('against-data', 'phi_1', '23.29', o['p1'])
row('against-data', 'phi_3', '63.86', o['p3'])
row('one-rule-phases', 'J, 1e-5', '3.14', o['J']*1e5, within=1.5)
row('against-data', 'm_c/m_s, errors', '0.8', (o['cs'] - 11.739)/0.0314)
row('against-data', 'm_b/m_s, errors', '1.2', (o['bs'] - 53.92)/0.12)
row('against-data', 'at m_H', '-1.5', (4.570 - 4.588)/0.012)
row('against-data', 'at the nucleon', '1.0', (4.600 - 4.588)/0.012)
row('against-data', 'fixed at M_a, errors', '63', (61.5 - 53.92)/0.12)
row('strong-phase-2', 'det M_d', '-1.8203', np.linalg.det(Md))
row('strong-phase-2', 'det M_u', '-580.75', np.linalg.det(Mu).real, within=2)
for n, v, pr in (('d', abs(ed[0]), '6.36'), ('s', ed[1], '125.88'), ('b', ed[2], '6802'),
                 ('u', abs(eu[0]), '2.90')):
    row('scale', 'm_%s, MeV'%n, pr, v*144.0706)
row('scale', 'm_c, GeV', '1.483', eu[1]*0.1440706)
row('scale', 'm_t, GeV', '404.1', eu[2]*0.1440706)
row('scale', 'the count over M', '1.0290', (27/8/pi*(1 - AL))**(4/9))
Ms = ed[1]*144.0706*1.00046/1.0290
row('scale-beyond-perturbative-running', 'M_s, MeV', '122.4', Ms)
row('scale-beyond-perturbative-running', 'M_s/m_p', '0.1304', Ms/938.272)
row('scale-beyond-perturbative-running', 'M_c, GeV', '1.442', eu[1]*0.1440706/1.0290, within=0.6)
ratio, light = our('m_u/m_d'), 2*our('m_s')/our('m_s/m_ud')
charm, bottom = OWN['mc']*GEV, OWN['mb']*GEV
obs = ((light*ratio/(1 + ratio), 2.16, 0.07), (light/(1 + ratio), 4.70, 0.07), (our('m_s'), 92.912, 0.66),
       (charm, 1.2729, 0.0045), (bottom, 4.186, 0.006))
ch = sum(((a - m)/(e/1.645))**2 for a, m, e in obs) + ((OWN['mt']*GEV - 162.5)/1.8)**2
row('scale', 'six masses', '12', ch)
row('scale', 'p', '0.06', distribution.sf(ch, 6))
row('scale', 'charm', '2.5', (charm - 1.2729)/0.0045*1.645)
row('scale', 'bottom', '2.2', (bottom - 4.186)/0.006*1.645)
row('scale', 'm_n - m_p, above, %', '36', 100*(our('m_n-m_p')/1.2933325 - 1))
row('scale', 'its own uncertainty', '8.4', our('m_n-m_p')/0.21)
row('scale', 'above m_e', '5.9', (1.754377 - 0.511)/0.21)
for v, m, e, pr in ((122.4, 127.0, 4.5, '1.0'), (1442, 1486, 21, '2.1'), (1442, 1485, 17, '2.5'),
                    (122.4, 123.3, 1.8, '0.5'), (1441.6, 1464, 21, '1.1')):
    row('scale-beyond-perturbative-running', 'below, errors', pr, (m - v)/e)
two = lambda k: (4*AL**2*(1 - 2*AL)/3 + 16*AL**3 if k == 2 else AL**2*(1 - AL)/3 + 2*AL**3)*1e6
row('color-cloud-cut', 'a stay of two, ppm', '58', two(2) - two(1))
row('color-cloud-cut', 'only where no gluon does, ppm', '18.4', two(1))
row('color-cloud-cut', '3 alpha_s = 1, %', '43', 100*(((1 - AL)*3/4*3)**(4/9) - 1))
row('color-cloud-cut', 'a strength of one, %', '12', 100*(1 - ((1 - AL)*3/4)**(4/9)))
row('color-cloud-cut', 'gluons alone, %', '0.32', 100*(1 - (1 - AL)**(4/9)))
row('color-cloud-cut', 'nine letters, %', '5', 100*((9/8)**(4/9) - 1))
row('color-cloud-cut', 'a second 1/4, MeV', '1.5', 1777*0.25*3*AL/2/pi, within=0.6)
row('color-cloud-cut', 'errors', '17', 1777*0.25*3*AL/2/pi/0.09)
q1 = (lambda P_: (setattr(chain, 'STEP_WEIGHT', 1.0), chain.quark_ratios(p.top_scale),
                  setattr(chain, 'STEP_WEIGHT', P_))[1])(chain.STEP_WEIGHT)
q0 = chain.quark_ratios(p.top_scale)
row('spectrum-basis', "|V_cb| with the top's cloud of light", '0.04192', abs(q0[2][1, 2]))
row('spectrum-basis', 'phi_3 with it', '63.86', chain.triangle(q0[2])[2])
mud = lambda q: (q[1][0] + q[0][0]*our('m_u/m_d')/0.4557)/2
row('against-data', 'm_c/m_ud with g = 1', '324',
    our('m_s/m_ud')*our('m_c/m_s')*(q1[0][1]/mud(q1))/(q0[0][1]/mud(q0)))
k_ = sqrt(1 - 0.00382**2)
first_row = lambda t: (lambda a, b: (a*a + b*b - 0.1*a*b)/(1 - 0.0025))((cos(t)*k_ - 0.97387)/0.00060,
        (sin(t)*k_ - 0.224357)/0.000887)
row('against-data', 'the first row: ours pays', '1.1', first_row(asin(o['Vus']/k_)))
row('against-data', 'the best unitary row pays', '1.0', minimize_scalar(first_row, bounds=(0.2, 0.25),
        method='bounded').fun)
row('against-data', 'the measured row', '0.9988', 0.97387**2 + 0.224357**2 + 0.0038887**2)
for n, (s0, e0), (u0, e1), pr in (('four flavors', (27.21, 0.08), (0.465, 0.024), '0.2'),
                                  ('three flavors', (27.37, 0.12), (0.485, 0.019), '4.0'),
                                  ("the Particle Data Group's", (27.30, 0.08), (0.473, 0.017), '2.1')):
    row('against-data', 'the two ratios with ' + n, pr,
        ((our('m_s/m_ud') - s0)/e0)**2 + ((our('m_u/m_d') - u0)/e1)**2)
row('against-data', 'm_b/m_s with the bottom at m_H, errors', '2.1', (our('m_b/m_s')/p.b_at_mH - 53.92)/0.12)
row('against-data', '%', '0.5', 100*(our('m_b/m_s')/p.b_at_mH/53.92 - 1))
row('against-data', 'm_c/m_s with every quark at m_H, errors', '3.2', (11.841 - 11.739)/0.0314)
q_ = chain.Point(near=base(), shift=dict(hadrons=0.027576 - base().dhad))
for name, pr in (('s', '0.4%'), ('c', '0.4%'), ('b', '0.2%'), ('t', '0.06%')):
    a_, b_ = (x.quark_mass('s', 2/GEV) if name == 's' else getattr(x, 'm' + name) for x in (q_, base()))
    row('scale', 'at the coupling by the e+ e- data, m_%s lower by' % name, pr, 1 - a_/b_)
row('scale', 'm_t(m_t) there', '161.40', q_.mt*GEV)
row('against-data', "the Particle Data Group's |V_ud| moved, errors", '3.2', (our('V_ud') - 0.9735)/0.00032)
close()
