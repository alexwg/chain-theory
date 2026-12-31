"""Secs. S6 (Histories), S7 (Spacetime), and S8 (Motion)."""
import math
from math import cos, degrees, exp, log, pi, sin, sqrt

import numpy as np
from scipy.integrate import quad

from ledger import bound, close, row, same
from ours import ALPHA, chain, MA, our, PROTON
from rules import alpha_inv, MEAS, MU_E, NT, O


# GeV m, GeV s
R = lambda m, e: (m/e)**2
cl = MU_E/R(963, 67)
hbar_c, sec = 1.973269804e-16, 6.582119569e-25
Om, H0, MPC = O['ob'] + O['oc'], our('H_0')/100, 3.0856776e22
OM = our('Omega_m')
OR = 9.15e-5
OL = 1 - OM - OR
EH = lambda a: sqrt(OM/a**3 + OR/a**4 + OL)
cH = 2997.92458/H0*MPC
row('least-information-reduced', 'exponent of the thinning, 3 N*', '163', 3*54.43)
row('least-information-reduced', 'a lepton of 69 ways over m_e', '1.06', R(69, 67))
row('least-information-reduced', 'first powers of the quarks', '4455', 27*165)
row('one-rule-principles', 'the chance of a way without a twist', '1', (9 - 3)**2/36)
row('one-rule-principles', 'of each of the eight others', '0.25', (0 - 3)**2/36)
# c enters twice, at the met end of each side of a pair
dm, em = PROTON/MEAS['mp'][0] - 1, MEAS['mp'][1]/MEAS['mp'][0]
w = 2*ALPHA**2*(1 - ALPHA)/3
row('one-rule-principles', 'c - 1 of a met end, in 10^-7', '2', dm/w*1e7, some=1.01,
    note='one digit with the error 5')
row('one-rule-principles', 'its error, in 10^-7', '5', em/w*1e7)
du = O['mu']/MEAS['mu'][0] - 1
x = log(O['mu']/R(963, 67))
row('one-rule-principles', "s of the muon's photon, in 10^-5", '1', du/x*1e5)
row('one-rule-principles', 'its error', '3', MEAS['mu'][1]/MEAS['mu'][0]/x*1e5)
row('one-rule-principles', 'bits shared at one to three', '0.81', -(0.25*log(0.25) + 0.75*log(0.75))/log(2))
row('one-rule-principles', 'the turn of a frame that gives three to two (degrees)', '39.2',
    degrees(math.acos(sqrt(3/5))))
row('one-rule-principles', 'bits of two labels at a qutrit', '3.17', 2*log(3)/log(2))
row('one-rule-principles', 'a mass with no letter at the qubit of a stored outcome', '2916', 36**3/16)
row('one-rule-principles', 'in place of', '46640', 36**3 - 16)
U = 36**3 - 16
for n, pr in ((1, '0.004'), (10, '0.04'), (13, '0.06'), (12, '0.05'), (9, '0.04')):
    row('one-rule-principles', 'v higher if %d of the sixteen count (%%)'%n, pr, 100*((U + n)**2/U**2 - 1))
row('one-rule-principles', 'v lower with 36^3 - 8^2 (%)', '0.21', 100*(1 - ((36**3 - 64)/U)**2))
row('one-rule-principles', 'the stored outcome is lost once in', '3600', 36**3/13, some=0.01)
row('one-rule-principles', 'v with the unit of light (GeV)', '110', (31104/U)**2*O['v'], some=0.013)
row('one-rule-principles', 'm_mu/m_e with the 79 ways', '178', R(117*9, 79))
row('one-rule-principles', 'low by (%)', '14', 100*(1 - R(117*9, 79)/206.77))
row('one-rule-principles', 'm_tau/m_e', '2806', R(155*27, 79))
row('one-rule-principles', '1/alpha(0) with sixteen left out', '136.97',
    alpha_inv({1: 79, 2: 48, 3: 42, 6: 3}, 31104 - 16))
row('one-rule-principles', 'N_t', '4.79e122', NT)
GN = 6.7088e-39
a = 4*log(2)*GN*hbar_c**2*1.0
row('one-rule-principles', 'N_t of the measured Lambda and G', '4.72e122',
    12*pi/(1.103e-52*4*log(2)*GN*hbar_c**2))
row('one-orientation', 'the overlap of the two states, over 1/9', '1',
    abs((11 + 8*np.exp(2j*pi/3) + 8*np.exp(4j*pi/3))/27)*9)
row('one-orientation', 'the order recorded, to', '0.98765', 1 - (1/9)**2)
row('sum-over-ledgers', 'random pairing, bits per half-ring cut of 12 ends', '3.27', 6*6/11)
row('shares', 'the shares at 45 degrees', '0.854', (1 + 1/sqrt(2))/2)
row('shares', 'the other', '0.146', (1 - 1/sqrt(2))/2)
bound('shares', 'off by a hundredth in 10^5 measurements', '1e-8', 2*exp(-2*1e5*1e-4))
row('five-rules', 'the mean nucleon higher (ppm)', '689', (939.56542 - 938.27209)/2/938.27209*1e6)
# Sec. S7 (Spacetime): the four-volume of the past light cone, in m^4, int dt (4 pi/3)(a chi)^3
V4 = quad(lambda a: 1/a**2/EH(a)/a**0*a**3*1*(4*pi/3)*quad(lambda b: 1/(b*b*EH(b)), a, 1)[0]**3/1, 1e-6, 1,
          limit=300)[0]*cH**4
V4 = quad(lambda a: 4*pi/3*(a*quad(lambda b: 1/(b*b*EH(b)), a, 1)[0])**3/(a*EH(a)), 1e-6, 1, limit=300)[0]*cH**4
nr = 0.1345*V4*(MA/hbar_c)**4
row('arrow-beginning', 'lg of the records in our past light cone', '241', log(nr)/log(10))
row('arrow-beginning', "lg of their number over the bits of the final horizon", '118', log(nr/NT)/log(10))
row('discreteness-lorentz', 'records in M_a^4', '0.1345', 1/2.727**2)
row('discreteness-lorentz', 'their spacing', '1.651', sqrt(2.727))
row('acts-rate-sprinkling', 'their spacing', '1.651', sqrt(2.727))
row('discreteness-lorentz', 'the bit scale, in 10^18 GeV', '7.33', MA/1e18)
row('discreteness-lorentz', 'rapidity to the horizon', '140', 0.5*log(NT), some=0.02)
row('geometry', 'lg of the curvature near the Earth per tick', '-92',
    log(4.4350e-3/6.371e6**3*(hbar_c/MA)**2)/log(10))
row('volume', 'Q^2', '0.1875', (sqrt(3)/4)**2)
k = (pi*0.1345/24)**0.25
row('acts-rate-sprinkling', 'a record along a long chain, least', '1.1', 1/(2.5*k))
row('acts-rate-sprinkling', 'most', '1.4', 1/(1.9*k))
row('acts-rate-sprinkling', '2^(1/4)', '1.189', 2**0.25)
row('scaffold-frame', 'coefficient at one tick', '1.1', 1.5*0.19*4)
row('scaffold-frame', 'at three ticks', '4.5', 1.5*0.19*16, some=0.03, note='the 0.19 has two digits')
chi_ = lambda a: quad(lambda b: 1/(b*b*EH(b)), a, 1, limit=300)[0]


def cone(z):
    ae = 1/(1 + z)
    T = chi_(ae)
    g = np.linspace(log(ae), 0, 4001)
    A = np.exp(g)
    s = np.concatenate([[0], np.cumsum((1/(A*A*np.array([EH(x) for x in A]))*A)[:-1]*np.diff(g)*0.5
                                       + (1/(A*A*np.array([EH(x) for x in A]))*A)[1:]*np.diff(g)*0.5)])
    s /= s[-1]
    return ae/sqrt(np.trapezoid(6*s*(1 - s)*A**4, s))


row('scaffold-frame', "the sum's weight from z = 1", '0.926', cone(1), some=0.001,
    note='on the edge of the last digit')
row('scaffold-frame', 'from last scattering, in 10^-3', '4.7', cone(1089.9)*1e3)
row('scaffold-frame', 'the background over its black body', '2e-5', cone(1089.9)**2)
row('scaffold-frame', 'the distance duality fails by (%)', '8', 100*(1/cone(1) - 1))
g = 106.75
T1 = (log(2)*45/(2*pi**2*g))**(1/3)
row('arrow-growth', 'every cell filled at (M_a)', '0.25', T1)
row('arrow-growth', "cells filled at the end of inflation", '3e-10', (float(chain.END['T'])/T1)**3)
ne = O['ob']*1.8788e-26/1.6735e-27*(1 - our('helium')/2)
row('laws-of-heat', 'light that electrons will scatter, in 10^-4', '7',
    ne*6.6524587e-29*cH*quad(lambda a: 1/(a**4*EH(a)), 1, np.inf)[0]*1e4)
e, s = 5e-6, 5.2
h = -(e*log(e) + (1 - e)*log(1 - e))/log(2)
row('laws-of-heat', 'bits of a photon of a black body', '5.2', 3.6016/log(2))
row('laws-of-heat', 'the share recorded again, in 10^-5', '5', 2*(e*s + h)/s*1e5)


def fall(n, swaps, runs=60000, seed=3):
    """n ticks as loops. A swap takes any two of them with the same chance. From two loops it makes one, and from one
    it makes two, half the time. The chance that the next swap lowers the entropy."""
    r = np.random.default_rng(seed)
    hit = 0
    for _ in range(runs):
        lab = list(range(n))
        for t in range(swaps + 1):
            i, j = r.integers(n), r.integers(n - 1)
            j += j >= i
            if t == swaps:
                hit += 0.5*(lab[i] == lab[j])
                break
            if lab[i] != lab[j]:
                a, b = lab[i], lab[j]
                lab = [a if x == b else x for x in lab]
            elif r.random() < 0.5:
                m = [q for q in range(n) if lab[q] == lab[i]]
                L = len(m)
                k = int(r.integers(1, L))
                r.shuffle(m)
                new = max(lab) + 1
                for q in m[:k]:
                    lab[q] = new
    return hit/runs


row('laws-of-heat', 'a swap lowers the entropy after five swaps', '0.02', fall(20, 5), some=0.25,
    note='by random draws')
row('laws-of-heat', 'after twenty', '0.24', fall(20, 20), some=0.1, note='by random draws')
# Sec. S8 (Motion)
row('motion-information', "Einstein's sum of 3/5 and 5/13", '0.8', (3/5 + 5/13)/(1 + 3/13))
th = 0.05
row('force-filter', 'a relativistic charge after 4000 ticks', '2217', th/2e-5*(sqrt(1 + (2e-5*4000/th)**2) - 1))
row('force-filter', "by Newton's law", '3200', 0.5*2e-5/th*4000**2)


def walk(p0, width, ticks, qE=0.0, spinor=None, phase=True, half=2):
    N = 16384
    x = np.arange(N) - N//2
    f = np.exp(-x**2/(half*width**2))
    k = 2*pi*np.fft.fftfreq(N)
    w = math.acos(cos(th)*cos(p0))
    env = f*(np.exp(1j*p0*x) if phase else 1)
    u, v = spinor
    a, b = env*u, env*v
    n = sum(abs(a)**2 + abs(b)**2)
    x0 = (x*(abs(a)**2 + abs(b)**2)).sum()/n
    C, S = cos(th/2), -1j*sin(th/2)
    for t in range(ticks):
        a, b = C*a + S*b, S*a + C*b
        a, b = np.roll(a, 1), np.roll(b, -1)
        if qE:
            a, b = a*np.exp(1j*qE*x), b*np.exp(1j*qE*x)
        a, b = C*a + S*b, S*a + C*b
    return (x*(abs(a)**2 + abs(b)**2)).sum()/n - x0


v0, p0 = 0.6, th*0.75
sp = np.array([sqrt((1 + v0)/2), sqrt((1 - v0)/2)])
row('motion-walk', 'v t of the packet', '1499', cos(th)*sin(p0)/sin(math.acos(cos(th)*cos(p0)))*2500)
d = walk(p0, 300, 2500, spinor=sp)
row('motion-walk', 'the packet moves', '1496', d, note='by the walk itself')
bound('motion-walk', 'without the phase, links from where it began', '2',
      abs(walk(p0, 300, 2500, spinor=sp, phase=False)))
row('force-filter', 'the packet at rest', '2214', walk(0, 500, 4000, qE=2e-5, spinor=np.array([1, 1])/sqrt(2)),
    some=0.001, note='by the walk itself')

# states and outcomes: two links of qubits and a swap of their inner ends (Lemma s-two-counts)
pauli = [np.array(m, complex) for m in ([[1, 0], [0, 1]], [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]])]
links = [np.kron(u, np.eye(2))@np.eye(2).reshape(4)/sqrt(2) for u in pauli]
found = [np.kron(np.kron(np.eye(2), np.outer(k, k.conj())), np.eye(2)) for k in links]
starts = [np.kron(k, m) for k in links for m in links]
for name, start in (('nothing holds the states of the links', starts), ('something holds them', starts[:1])):
    r, basis = len(start), np.array(start).T
    left = [np.trace(basis.conj().T@f@basis).real for f in found]
    same('outcome-undone', name + ': states at the start, and exp H of the swap', (r, 4),
         (int(np.linalg.matrix_rank(basis)), round(exp(-sum(x/r*log(x/r) for x in left)))))
    same('outcome-undone', name + ': what each outcome leaves', [r/4]*4, [round(float(x), 12) for x in left])
k = [1]*79 + [2]*48 + [3]*42 + [6]*3
same('outcome-undone', 'the junction with the records alike and not the ways, exp H', 2534,
     round(9*exp(log(172) + sum(log(x) for x in k)/172)))
row('outcome-undone', 'the same without the string, a ninth of it', '281.6', exp(log(172) + sum(log(x) for x in k)/172))
row('outcome-undone', 'the proton with it, lighter by, %', '22', 100*(1 - (exp(log(172) + sum(log(x) for x in k)/172)/319)**2))
old, new = np.outer(starts[0], starts[0].conj()), np.kron(np.outer(links[0], links[0].conj()), np.eye(4))
row('sum-over-ledgers', 'an old pair again, if something holds the outcome', '0.25',
    np.trace(sum(f@old@f for f in found)@new).real)

# the volume: four ends on two qutrits whose three links are all full
pairing = [np.einsum(s, *2*[[[0, 1], [-1, 0]]]).reshape(16) for s in ('ab,cd->abcd', 'ac,bd->abcd')]
onto = np.linalg.pinv(np.array(pairing))@np.array(pairing)
fits = np.zeros(16)
fits[[0b0011, 0b1100]] = 1/sqrt(2)
row('volume', 'two qutrits with three full links: their singlet part, bases that fit', '0.6667', fits@onto@fits, note='two thirds')
row('volume', 'the same, in the mean over the turns of the ends', '0.125', np.trace(onto)/16)
close()
