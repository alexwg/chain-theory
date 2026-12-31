"""Secs. S21, confinement and QCD's scales, and S22, hadrons."""
from math import exp, hypot, log, pi, sqrt

from scipy.integrate import quad
from scipy.optimize import brentq

from ledger import close, row
from ours import AINV, AL, base, chain, hadrons, MA, MEV, MUON, our, PROTON, pub


p = base()
q = p.q
hb = 197.3269804
mp = 938.27209


def lam(a, mu, nf, n=5):
    """Lambda in MS-bar for nf flavors from a = alpha_s/pi at mu, by the exact integral over n loops of the beta
    function"""
    b = chain.beta_qcd(nf)[:n]
    b0, r = b[0], b[1]/b[0]
    f = lambda x: 1/(x*x*sum(y*x**i for i, y in enumerate(b))) - 1/(b0*x*x) + r/(b0*x)
    return mu*exp(-0.5*(1/(b0*a) + r/b0*log(b0*a) - quad(f, 0, a, epsrel=1e-10)[0]))


L3, L4, L5, L6 = (lam(a, m*MEV, nf) for a, m, nf in ((q.a3c, q.mc, 3), (q.a4b, q.mb, 4), (q.a5b, q.mb, 5),
        (q.a6t, q.mt, 6)))


def from_als(als, mc=1273.0, mb=4183.0, MZ=91187.6):
    x = chain.QCD(mc/MEV, mb/MEV, 162600/MEV, MZ/MEV, alpha_s=als)
    return lam(x.a3c, mc, 3), lam(x.a4b, mb, 4), lam(x.a5b, mb, 5)


# Sec. S21 (Confinement)
x = from_als(0.1183)
row('qcd-scales', 'Lambda3 at 0.1183', '338.0', x[0], within=6, note="the paper gives it at other quark masses")
row('qcd-scales', 'Lambda4', '295.3', x[1], within=8)
row('qcd-scales', 'Lambda5', '212.5', x[2], within=6)
g = brentq(lambda a: from_als(a)[0] - 344.4, 0.115, 0.122)
row('qcd-scales', 'alpha_s from 344.4 MeV', '0.11876', g, within=6)
row('qcd-scales', 'Lambda3', '350', L3)
row('qcd-scales', 'Lambda5', '222', L5)
row('qcd-scales', 'Lambda6', '95', L6)


def loops(n):
    """the whole way from alpha_s(M_Z) at n loops, with matching at n - 1"""
    b, s3 = chain.beta_qcd, chain.step_a
    chain.beta_qcd = lambda nf: b(nf)[:n]
    def st(a, nl):
        c3, c4 = pub.step_a_34(nl)
        return a*(1 + (2/9*3 - 13/48*4/3)*0.5*a**2*(n > 2) + c3*a**3*(n > 3) + c4*a**4*(n > 4))
    chain.step_a = st
    try:
        y = chain.QCD(q.mc, q.mb, q.mt, p.MZ, alpha_s=p.alpha_s)
        return lam(y.a3c, q.mc*MEV, 3, n)
    finally:
        chain.beta_qcd, chain.step_a = b, s3


full = loops(5)
for n, pr in ((2, '7.4'), (3, '1.2'), (4, '0.3')):
    row('qcd-scales', '%d loops, Lambda3 larger by, %%'%n, pr, 100*(loops(n)/full - 1), within=2.1)
y = from_als(p.alpha_s)
row('qcd-scales', 'our own m_c and m_b, MeV', '0.4', L3 - from_als(p.alpha_s, 1272.9, 4186.0, p.MZ*MEV)[0],
    within=2)
h = 1e-4
row('qcd-scales', 'd ln Lambda3/d alpha_s', '43.5', (log(from_als(0.1191
        + h)[0]) - log(from_als(0.1191 - h)[0]))/2/h, within=1.5)
row('qcd-scales', 'the error of alpha_s', '0.00006', sqrt(sum((chain.Point(near=p, shift={k: x}).alpha_s
        - p.alpha_s)**2 for k, x in (('nucleon', 0.0081), ('hadrons', 4.8e-5), ('inv_alpha', 1e-3)))))
row('qcd-scales', 'in %, for 0.00006', '0.3', 43.5*6e-5*100)
R = L3/mp
row('qcd-scales', 'Lambda3 over the nucleon', '0.373', R)
there = pub.quarks_at('rqcd')
row('qcd-scales', "our m_s below the lattice's at the nucleon's point, %", '0.3', 100*(1 - p.own[1]/there[1]))
row('qcd-scales', 'our m_ud above it, %', '0.1', 100*(p.own[0]/there[0] - 1))
row('qcd-scales', 'the nucleon lighter by, %', '0.01', -100*p.bend)
TC = 157.8*sqrt(8)*0.14474/hb
t0 = 0.708
r0 = 0.809
sg = 0.1061
k = p.lam3*MEV
s8 = t0*hb/k
for l, n, v, pr in (('qcd-scales', 'Lambda3', L3, '350'), ('qcd-scales', 'Lambda5', L5, '222'),
                    ('qcd-scales', 'r_0, fm', r0*hb/k, '0.456'),
                    ('qcd-scales', 'sqrt sigma', sqrt(sg)*sqrt(8)*hb/s8, '456'),
                    ('qcd-scales', 'T_c', TC*hb/s8, '162')):
    row(l, n, pr, v)
for l, n, v, m, e, pr, pc in (('qcd-scales', 'Lambda3', L3, 338, 10, '1.2', '3.6'),
                              ('qcd-scales', 'Lambda5', L5, 213, 8, '1.2', '4.4'),
                              ('qcd-scales', 'r_0', r0*hb/k, 0.4701, 0.0036, '-4.0', '-3.1'),
                              ('qcd-scales', 'sqrt sigma', sqrt(sg)*sqrt(8)*hb/s8, 445, 7, '1.5', '2.4'),
                              ('qcd-scales', 'T_c', TC*hb/s8, 157.8, 0.6, '7.0', '2.6')):
    row(l, n + ', errors', pr, (v - m)/e, within=1.5)
    row(l, n + ', %', pc, 100*(v/m - 1), within=1.5)
row('qcd-scales', 'T_c sqrt(8 t0)', '0.327', 157.8*sqrt(8)*0.14474/hb)
row('qcd-scales', 'T_c, the mean', '157.8', (156.5/2.25 + 158.0/0.36)/(1/2.25 + 1/0.36))
a = 340.0
for n, v, pr in (('Lambda3', 0.3620*mp, '340'), ('r_0', r0*hb/(0.3620*mp), '0.470'),
                 ('sqrt sigma', sqrt(sg)*sqrt(8)*0.3620*mp/t0, '442'), ('T_c', 0.327*0.3620*mp/t0, '157')):
    row('qcd-scales', "at the lattice's point, " + n, pr, v, within=1.1)
row('qcd-scales', 'the nucleon, MeV', '968', L3/0.3620)
row('qcd-scales', 'above, %', '3.1', 100*(R/0.3620 - 1))
row('qcd-scales', "times the lattice's error", '1.4', (R - 0.3620)/0.0083)
row('qcd-scales', 'chi^2', '1.9', ((R - 0.3620)/0.0083)**2, within=0.6)
row('qcd-scales', 'good to 1%', '3', (R - 0.3620)/0.00362, within=0.6)
y = [from_als(z, q.mc*MEV, q.mb*MEV, p.MZ*MEV)[0]/mp for z in (0.11851, 0.11851 + 0.00049)]
row('qcd-scales', 'alpha_s = 0.1185 asks for', '0.363', y[0])
row('qcd-scales', 'its error', '0.008', y[1] - y[0], within=1)
al = 2/p.at_Ma[0]
ex = -2*pi/7/al
pw = -26/2/49*log(7*al/4/pi)
row('qcd-scales', 'the exponent', '-46.96', ex)
row('qcd-scales', "the power's logarithm", '1.21', pw)
row('qcd-scales', 'two loops, MeV', '98.3', MA*1e3*exp(ex + pw))
row('qcd-scales', 'one loop, MeV', '29.5', MA*1e3*exp(ex))
row('qcd-scales', 'five loops, MeV', '98.5', lam(al/pi, MA*1e3, 6))
row('qcd-scales', 'every coupling running, MeV', '95', L6)
al2 = 1/52.3445
ex2 = -2*pi/7/al2
pw2 = -26/2/49*log(7*al2/4/pi)
row('confinement-tests', 'the two-loop term', '-100.7', 102 - 38/3*16)
row('confinement-tests', 'where it stops', '0.042', 4*pi/302)
row('confinement-tests', '6/g_3^2', '25', 6/p.at_Ma[3][2])
row('confinement-tests', 'a sheet', '37.5', 25*1.5)
row('confinement-tests', "Z_3's own", '0.67', 2/3*log(1 + sqrt(3)))
row('junction-number', 'quarks', '1.6', 3/1.84)
# Sec. S22 (Hadrons): the static numbers, and the count of an emission
A = lambda e: 16/(81 + 63*e)
gA = lambda e: 5/3*(1 - A(e)*(1 + 4/3*e))
g8 = lambda e: 1 - A(e)*(3 - 2/3*e)
DS = lambda e: 1 - A(e)*(3 + 7/3*e)
FD = lambda e: (gA(e) + g8(e))/(3*gA(e) - g8(e))
du = lambda e: A(e)*(1 - sqrt(e)/3)
ep = brentq(lambda e: FD(e) - 0.58, 0.1, 1.0)
row('nucleons', 'states', '5832', 18**3)
row('nucleons', 'g_A/5', '-0.2551', -1.2753/5, within=0.6)
row('nucleons', 'errors', '5.0', (0.340 - 0.25506)/0.017)
row('nucleons', '%', '25', 100*(1 - 0.25506/0.340))
row('nucleons', 'epsilon at F/D = 0.58', '0.431', ep, within=1.5)
e = 0.431
for l, n, v, pr in (('nucleons', 'a', A(e), '0.148'), ('nucleons', 'g_A', gA(e), '1.278'),
                    ('nucleons', 'Delta Sigma', DS(e), '0.407'), ('nucleons', 'Delta s', -e*A(e), '-0.064'),
                    ('nucleons', 'd - u', du(e), '0.116'), ('nucleons', '81 g_A + 25 g_8', 81*gA(e) + 25*g8(e),
                                                            '118.5'), ('nucleons', '11/27', 1 - 16/27, '0.407'),
                    ('nucleons', '100/81', 100/81, '1.235'), ('nucleons', '325/243', 325/243, '1.337'),
                    ('nucleons', '49/81', 49/81, '0.60'), ('nucleons', '290/243', 290/243, '1.19'),
                    ('emission-probability-flips-count', 'a at one', A(1.0), '0.1111')):
    row(l, n, pr, v)
f = lambda gA_: gA_ - 0
FmD = lambda g: (lambda G8: (G8 - g)/2)((3200/27 - 81*g)/25)
row('nucleons', 'F - D by the measured g_A', '-0.333', FmD(1.2753))
row('nucleons', 'its error', '0.003', 0.0013*(81/25 + 1)/2)
row('nucleons', 'with 1.250(8)', '-0.280', FmD(1.250))
row('nucleons', 'errors', '3.5', (0.340 - 0.280)/0.017)
row('nucleons', '%', '18', 100*(1 - 0.280/0.340))
row('nucleons', 'the left side', '114.9', 81*1.264 + 25*0.50)
row('nucleons', 'its error', '1.2', hypot(81*0.009, 25*0.03), within=1.6)
row('nucleons', 'below, %', '3.0', 100*(1 - 114.9/118.5))
row('nucleons', '8% lower', '8', 100*(1 - 0.612/0.6667))
row('nucleons', '15% low', '15', 0.15*100, within=2)
row('nucleons', 'the suppression', '0.4336', (3*0.613/2.7928)**2)
row('nucleons', 'its error', '0.0057', 2*0.004/0.613*0.4336)
e = 0.4336
row('nucleons', 'F/D', '0.580', FD(e))
row('nucleons', 'F - D', '-0.339', (g8(e) - gA(e))/2)
aa = (1 - 1.2753*3/5)/(1 + 4/3*0.4336)
row('nucleons', 'a, with g_A', '0.1488', aa)
row('nucleons', 'Delta Sigma, with g_A', '0.403', 1 - aa*(3 + 7/3*0.4336))
row('nucleons', 'd - u, with g_A', '0.116', aa*(1 - sqrt(0.4336)/3))
row('junction-records', 'ways that m_p/m_e asks for', '318.997', 67*sqrt(1836.153)/9)
row('nucleon-moments', 'larger than the measured, %', '2.7', 100*(1.5/1.45989802 - 1))
row('nucleon-moments', 'g_A of the lattice, errors', '1.8', (1.264 - 1.250)/0.008)
row('nucleon-moments', '%', '1.1', 100*(1.264/1.250 - 1))
row('nucleon-moments', 'mu_p, %', '0.8', 100*(1 - our('mu_p')/2.7928))
row('nucleon-moments', 'mu_n, %', '2.7', 100*(1 + our('mu_n')/1.913))
row('nucleon-moments', 'their ratio', '-1.49', our('mu_p')/our('mu_n'))
row('nucleon-moments', '%', '1.9', 100*(-our('mu_p')/our('mu_n')/1.459898 - 1))
row('nucleon-moments', '3 g_A/5', '0.77', 3*1.2753/5)
row('nucleon-moments', 'errors, first', '2.4', (gA(ep) - 1.2753)/0.0013)
row('nucleon-moments', 'errors, second', '3.5', (gA(ep) - 1.250)/0.008)
row('nucleon-moments', '%', '0.2', 100*(gA(ep)/1.2753 - 1))
row('nucleon-moments', '%, second', '2.3', 100*(gA(ep)/1.250 - 1))
row('nucleon-moments', 'below the count, errors', '0.9', (0.407 - 0.35)/0.07, within=1.5)
row('nucleon-moments', '%', '17', 100*(0.41/0.35 - 1), within=0.6)
row('spin-shares', 'the mean of B_g', '-0.005', (0.01/0.0016 - 0.05/0.0036 + 0.05/0.0169)/(1/0.0016 + 1/0.0036
        + 1/0.0169))
row('spin-shares', '-C_F alpha_s/3pi', '-0.04', -4/3*0.30/3/pi)
v = hadrons()
row('hadrons', 'm_s/m_ud', '27.22', our('m_s/m_ud'))
row('hadrons', 'm_ud', '3.405', our('m_s')/our('m_s/m_ud'))
row('hadrons', 'below three flavors, errors', '1.7', (27.42 - our('m_s/m_ud'))/0.12)
row('hadrons', '%', '0.7', 100*(27.42/our('m_s/m_ud') - 1))
for k_, l, pr in (('omega', 'hadrons', '-1.6'), ('pi+', 'hadrons', '-0.5'), ('K+', 'hadrons', '-0.6'),
                  ('Lambda', 'hadrons', '-0.8'), ('eta', 'hadrons', '0.6'), ('J/psi', 'hadrons', '0.0'),
                  ('Upsilon', 'hadrons', '-0.2'), ('r_M_n', 'low-energy-constants', '-4.7'),
                  ('c_1', 'low-energy-constants', '-17'), ('tau_pi+', 'low-energy-constants', '5.1')):
    row(l, k_ + ', %', pr, 100*(v[k_]['ours']/v[k_]['measured'] - 1))
COUNTED = 'Lambda Sigma Xi Delta Sigma* Xi* Omega eta eta_prime rho K* omega phi pi+ K+ J/psi Upsilon'.split()
row('hadrons', 'the largest miss, %', '1.6',
    max(abs(100*(v[n_]['ours']/v[n_]['measured'] - 1)) for n_ in v if n_ in COUNTED))
r = 2.52/2.41
w = [(r, 0.1311), (1.085, 0.114), (1.083, 0.069)]
m = sum(x_/s_**2 for x_, s_ in w)/sum(1/s_**2 for x_, s_ in w)
row('hadrons', "BMW's charge", '1.05', r)
row('hadrons', 'its error', '0.13', r*hypot(0.29/2.52, 0.12/2.41))
row('hadrons', 'the mean', '1.077', m)
row('hadrons', 'its error', '0.054', 1/sqrt(sum(1/s_**2 for x_, s_ in w)), within=0.6)
row('hadrons', "QCD's part", '2.75', 1.077*2.557)
row('hadrons', 'its error', '0.14', 0.054*2.557)
row('hadrons', 'the sum', '1.75', 1.077*2.557 - 1.0)
row('hadrons', 'its error', '0.21', hypot(0.138, 0.16))
row('hadrons', 'above, %', '36', 100*(1.754/1.29333 - 1))
row('hadrons', 'its own uncertainty, %', '12', 100*0.21/1.754)
row('hadrons', "m_d - m_u, in the lattice's unit", '2.557', 2.551*1.00235, within=1.5, note='2.551 in ours')
d_ = 2*our('m_s')/our('m_s/m_ud')*(1 - our('m_u/m_d'))/(1 + our('m_u/m_d'))
row('hadrons', 'm_d - m_u, in ours', '2.551', d_, within=1.6)
row('hadrons', 'the sum with 1.106(43)', '1.80', 1.106*2.557 - 1.0, within=3)
row('hadrons', 'its error', '0.18', hypot(0.043*2.557, 0.16), within=1.6)
row('hadrons', 'with light -0.75', '2.00', 2.754 - 0.75)
row('hadrons', 'of the miss, the mass difference', '0.15', (2.557 - 2.41)*1.05)
row('hadrons', 'the charge', '0.08', (1.077 - 1.05)*2.557, within=1.1)
row('hadrons', 'ours above, errors', '0.8', (2.557 - 2.41)/0.18)
row('hadrons', '%', '6', 100*(2.557/2.41 - 1))
row('hadrons', 'm_u/m_d for 2.41', '0.48', (lambda s: (1 - s)/(1 + s))(2.41/2/3.412), within=1)
row('low-energy-constants', 'm_N sqrt(8 t0)', '1.955', 941.7*0.4098/hb, within=1.1)
row('low-energy-constants', 'the later fit', '1.958', 938*0.412/hb, within=0.7)
row('low-energy-constants', 'sqrt t0 at our nucleon', '0.1455', 1.9552*hb/937.5/sqrt(8),
    note='with the nucleon of QCD alone, 937.5 MeV')
row('low-energy-constants', 'f_pi', '129.5', 0.2698/1.9552*mp)
row('low-energy-constants', 'f_pi from the Omega', '128.7', 130.19*0.14389*sqrt(8)/hb/1.9552*mp, within=6,
    note='sqrt t0 0.14389(81)')
row('low-energy-constants', 'measured over our |V_ud|', '130.5', 127.13/our('V_ud'))
row('low-energy-constants', 'tau(pi+) at the measured mass', '26.5', our('tau_pi+')*(our('pi+')/139.57039)**6.4)
row('low-energy-constants', '%', '1.8', 100*(26.5/26.033 - 1))
row('low-energy-constants', 'the gamma gamma mean', '7.44', (lambda z: sum(x_/s_**2 for x_, s_ in z)/sum(1/s_**2
        for x_, s_ in z))([(7.17, 0.48), (7.11, 0.49), (7.50, 0.50), (7.60, 0.27)]))
row('low-energy-constants', 'its error', '0.20', 1/sqrt(sum(1/s_**2 for s_ in (0.48, 0.49, 0.50, 0.27))))
gS = 1 - 2*du(0.431)
row('nucleons-splitting-letter-terms', 'the scalar charge', '0.769', gS)
row('nucleons-splitting-letter-terms', "the lattice's charge where the counts stand", '0.793', 1.077*92.69/125.9)
row('nucleons-splitting-letter-terms', 'its error', '0.040', 0.054*92.69/125.9)
mdu = (0.0441228 - 0.0201072)*144.0706
row('nucleons-splitting-letter-terms', 'm_d - m_u of the counts', '3.460', mdu, within=0.6)
row('nucleons-splitting-letter-terms', 'the term', '2.66', gS*3.460)
row('nucleons-splitting-letter-terms', 'the check', '1.36', gS*3.460 - 1.30)
row('nucleons-splitting-letter-terms', '%', '5.2', 100*((gS*3.460 - 1.30)/1.29333 - 1), within=1.1)
row('nucleons-splitting-letter-terms', 'with 0.58', '2.1', gS*3.460 - 0.58)
row('nucleons-splitting-letter-terms', 'with 0.75', '1.9', gS*3.460 - 0.75)
row('nucleons-splitting-letter-terms', 'm_n/m_e', '1838.81', PROTON + (gS*3.460 - 1.30)/MEV, within=1)
row('nucleons-splitting-letter-terms', 'ppm', '71', ((PROTON + (gS*3.460 - 1.30)/MEV)/1838.68366 - 1)*1e6,
    within=2.1)
row('nucleons-splitting-letter-terms', 'the Sigmas', '5.3', 2*gS*3.460)
row('nucleons-splitting-letter-terms', "the Xis, QCD's part", '2.7', gS*3.460)
row('nucleons-splitting-letter-terms', 'the Xis', '3.8', gS*3.460 + 1.14)
row('nucleons-splitting-letter-terms', 'low by, %', '34', 100*(1 - 2*gS*3.460/8.08))
row('nucleons-splitting-letter-terms', '%', '45', 100*(1 - (gS*3.460 + 1.14)/6.85), within=0.6)
r = (1232 - 938.92)/(1232 + 938.92)
s1, s2 = (2 + 2*r)/(1 - 2*r), (1 + 4*r)/(1 - 2*r)
row('nucleons-splitting-letter-terms', 'the pattern', '3.1', s1)
row('nucleons-splitting-letter-terms', 'the pattern', '2.1', s2)
row('nucleons-splitting-letter-terms', 'the Sigmas', '8.3', s1*2.66, within=1)
row('nucleons-splitting-letter-terms', 'the Xis', '6.8', s2*2.66 + 1.14, within=1)
MN, MS, MX = 938.919, 1193.15, 1318.28
row('splittings-one-response', 'ratio', '3.03', (MX - MN)/(MX - MS))
row('splittings-one-response', 'ratio', '2.03', (MS - MN)/(MX - MS))
rr = (92.68598 - 3.405)/2.551
row('splittings-one-response', 'the ratio of the masses', '35.0', rr)
for n, v_, pr, la, pl in (('n - p', MX - MS, '3.58', 2.52, '1.42'), ('Sigma', MX - MN, '10.84', 8.09, '1.34'),
                          ('Xi', MS - MN, '7.26', 5.53, '1.31')):
    row('splittings-one-response', n, pr, v_/rr, within=1.1)
    row('splittings-one-response', n + " over the lattice's", pl, v_/rr/la, within=1.1)
row('splittings-one-response', "the Sigma's charge, BMW", '3.36', 8.09/2.41)
row('splittings-one-response', 'the mean', '3.40', (lambda z: sum(x_/s_**2 for x_, s_ in z)/sum(1/s_**2
        for x_, s_ in z))([(3.36, 0.18), (3.98, 0.23), (2.75, 0.26)]))
row('splittings-one-response', 'the mean, Xi', '2.19', (lambda z: sum(x_/s_**2 for x_, s_ in z)/sum(1/s_**2
        for x_, s_ in z))([(2.29, 0.15), (2.57, 0.11), (1.52, 0.14)]), within=1,
    note='from the rounded charges')
st = lambda z: (lambda m: sqrt(sum(((x_ - m)/s_)**2 for x_, s_ in z)/2)/sqrt(sum(1/s_**2
        for x_, s_ in z)))(sum(x_/s_**2 for x_, s_ in z)/sum(1/s_**2 for x_, s_ in z))
row('splittings-one-response', 'its error, stretched', '0.31', st([(3.36, 0.18), (3.98, 0.23), (2.75, 0.26)]))
row('splittings-one-response', 'Xi', '0.32', st([(2.29, 0.15), (2.57, 0.11), (1.52, 0.14)]), within=0.6)
row('splittings-one-response', 'the Sigmas', '8.70', 3.40*2.557, within=1)
row('splittings-one-response', 'above, %', '8', 100*(8.70/8.08 - 1))
row('splittings-one-response', 'below, %', '2', 100*(1 - 6.74/6.85))
row('splittings-one-response', 'the Xis', '6.74', 2.19*2.557 + 1.14)
for x_, pr in ((3.36, '8.6'), (3.98, '10.2'), (2.75, '7.0')):
    row('splittings-one-response', 'one charge', pr, x_*2.557)
row('splittings-one-response', 'asked for by the Sigma', '3.16', 8.08/2.557)
row('splittings-one-response', 'four flavors, errors', '0.4', (0.465 - 0.455)/0.024)
row('splittings-one-response', 'three, errors', '1.6', (0.485 - 0.455)/0.019)
row('splittings-one-response', '%', '2', 100*(0.465/0.455 - 1))
row('splittings-one-response', '%', '7', 100*(0.485/0.455 - 1))
# the photons at the junction: the loss in the proton's ratio by other rules, in parts per million and in
# errors
P0 = (2871/67)**2
a = AL
ours = P0*(1 - a**3)*(1 - a**3 - a*a*(1 - a)/3)
er = 3.2e-8/1836.152673426
ppm = lambda f: (f*P0/ours - 1)*1e6
join = lambda a, k=1/3: a*a*(1 - a)*k
row('coupling-events-closure', 'the count alone misses by, ppm', '18.40', ppm(1.0))
row('coupling-events-closure', 'no event', '18.4', ppm(1.0))
Qs = 2/3, 2/3, -1/3
row('coupling-events-closure', "the string's share, two thirds", '14.8',
    ppm((1 - (a*4/9)**3)*(1 - (a*4/9)**3 - join(a*4/9))), within=0.8)
row('coupling-events-closure', 'Poisson, ppm', '0.14',
    (lambda t: ppm((1 - t**3)*(1 - t**3 - join(t))))(1 - exp(-a)), within=1.5)
S = lambda t: (1 - t**3)*(1 - t**3 - join(t))
row('coupling-events-closure', 'errors, two lines, 1e6', '1', abs(ppm(S(1/97.5)))*1e-6/er/1e6, within=0.6)
row('coupling-events-closure', '172/N, 1e5 errors', '4.6', ppm(S(172/31104))*1e-6/1.7e-11/1e5, within=0.62)
row('coupling-events-closure', '319/N, 1e6 errors', '-1.1', ppm(S(319/31104))*1e-6/er/1e6)
row('coupling-events-closure', 'half a crossing, 1e5 errors', '8', ppm(S(a/2))*1e-6/er/1e5)
row('coupling-events-closure', '1 - e^-alpha, 1e3 errors', '8', ppm(S(1 - exp(-a)))*1e-6/er/1e3, within=0.6)
row('coupling-events-closure', 'alpha/(1+alpha), 1e4', '1.6', ppm(S(a/(1 + a)))*1e-6/er/1e4, within=1)
row('coupling-events-closure', 'alpha + alpha^2, 1e4', '-1.6', ppm(S(a/(1 - a)))*1e-6/er/1e4, within=1)
G = lambda f1, j: (1 - f1)*(1 - f1 - j)
for l, n, f_, pr in (('coupling-events-closure', 'a join at every two slots', G(a**3, 3*join(a)), '-35'),
                     ('coupling-events-closure', 'a join at none', G(a**3, 0), '17.6'),
                     ('coupling-events-closure', 'the pairs that differ', G(a**3, join(a, 2/3)), '-17.6'),
                     ('coupling-events-closure', 'yes and no both recorded', G(a**3, join(a, 4/9)), '-5.9'),
                     ('coupling-events-closure', 'the pair ket alone', G(a**3, join(a, 1/9)), '11.7'),
                     ('coupling-events-closure', 'nothing lost at three', 1 - join(a), '0.8'),
                     ('coupling-events-closure', 'one set of events', 1 - a**3 - join(a), '0.4'),
                     ('coupling-events-closure', 'recorded at the other as well', 1 - a**3*2 - join(a) - a*a,
                      '-54'), ('coupling-events-closure', 'one passage for all', 1.0, '18.4'),
                     ('coupling-events-closure', 'a third at each', S(a/3), '16.4')):
    row(l, n + ', ppm', pr, ppm(f_), within=1.1)
row('coupling-events-closure', 'the same in errors, 1e4', '2.3', ppm(1 - a*a/3 - 2/3*a**3)*1e-6/er/1e4,
    within=1)
row('coupling-events-closure', 'the ratio', '1836.152673437', ours)
row('coupling-events-closure', 'errors', '0.4', (ours - 1836.1526734241)/3.13e-8)
row('coupling-events-closure', 'the alpha^5 term, 1e-8', '1.27', a**5/3*PROTON*1e8)
row('coupling-events-closure', 'the coefficient of alpha^4', '-0.002', -1.09e-8/PROTON/a**4)
row('coupling-events-closure', 'its error', '0.006', er/a**4)
row('coupling-events-closure', 'alpha^6 in errors', '0.01', a**6/er)
row('coupling-events-closure', 'one way left on each, m_mu/m_e', '202.1', ((107*9 + 2*9)/(67 + 2))**2,
    within=1.1)
row('coupling-events-closure', '(2.55)', '2.55', (107/67)**2)
row('flavor-closure', 'the Lambda, MeV', '1741', mp*((2871 + 1040)/2871)**2)
row('flavor-closure', '%', '56', 100*(1741/1115.683 - 1))
row('flavor-closure', 'a step, MeV', '5.9', mp*2*9/2871)
row('flavor-closure', 'of it', '0.22', 1.29333/5.9)
row('flavor-closure', 'MeV', '0.0173', 18.4e-6*mp)
row('flavor-closure', 'of the uncertainty', '0.08', 0.0173/0.21)
row('flavor-closure', "of the electromagnetic part", '0.108', 0.0173/0.16)
row('weak-cloud', 'G_F m_p^2, 1e-5', '1.03', 1.1663788e-5*0.93827**2*1e5)
row('weak-cloud', 'x eV over', '0.016', er*mp*1e6)
w8 = [(0.64, 0.05), (0.72, 0.06), (0.86, 0.10), (0.97, 0.28)]
mm = sum(x_/s_**2 for x_, s_ in w8)/sum(1/s_**2 for x_, s_ in w8)
row('junction-number', 'one slope for the four, chi^2', '5.0', sum(((x_ - mm)/s_)**2 for x_, s_ in w8))
row('coupling-events-closure', "alpha's measurements with two thirds at the qutrit, 1/alpha(0)", '225',
    31104/((28 + 36*sqrt(3))*4/9 + (48 + 48*sqrt(2))*2/3 + 3 + 6*sqrt(3) + 3*sqrt(6)))
row('coupling-events-closure', "each quark's own charge, ppm", '16.6',
    ppm(1 - a*a*(1 - a)/3*(16 + 4 + 4)/243 - 2*a**3*16/729))
row('coupling-events-closure', 'one event at the records of light, 1/alpha(0)', '137.0385', AINV*(1 + 18.40e-6))
row('coupling-events-closure', 'm_mu/m_e, errors', '827', 18.4e-6*MUON/4.6e-6)
row('coupling-events-closure', 'three events at each corner, ppm', '2.3', 6*a**3*1e6)
row('coupling-events-closure', 'the ways of the third', '957', 2871/3)
close()
