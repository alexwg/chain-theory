"""quark_matrices: the two mass matrices of the quarks (eq:s-counts) with every factor free, and what they give. The
unit of masses is (1125/67)^2 m_e. The factor corr converts the ratios of the matrices into those that are compared,
by the clouds of the photon and the weak bosons at our own solution.
"""
from math import degrees, radians, sin, sqrt

import numpy as np
from scipy.optimize import fsolve

from ours import our


G = (2915/2912)**2


def matrices(S=(85, 1125, 4455), g=G, w=(6, 3, 1), label=1.5, down=None, up=None, exchange=1/sqrt(6), share=79/172,
             carry=9/4, n=(2, 2, 3), string=8/9, td=(0, 1, 3), tu=(1, 1, 3), phase=(90, 30),
             size=(sqrt(3), sqrt(3)), basis=-1, stop=None, share_top=None):
    s = np.array(S)/S[1]
    dl, ul = down or label, up or label
    su = s if stop is None else np.array([s[0], s[1], stop/S[1]])
    r = np.array([share, share, share_top or share])
    def D(t):
        M = np.array([[t[0]*s[0]**2, sqrt(w[0]*w[1])*s[0]*dl*exchange*g, 0],
                      [0, t[1], sqrt(w[1]*w[2])*s[2]*exchange*g],
                      [0, 0, t[2]*s[2]**2]])
        return M + np.triu(M, 1).T
    U = np.zeros((3, 3), complex)
    f = [size[0]*ul*exchange*g*np.exp(1j*radians(phase[0])), size[1]*string*exchange*g*np.exp(1j*radians(phase[1]))]
    for i in range(3):
        U[i, i] = tu[i]*r[i]*(carry**n[i]*su[i])**2
    for i in range(2):
        U[i, i + 1] = sqrt(r[i]*r[i + 1])*carry**(n[i] + n[i + 1])*su[i]*su[i + 1]*f[i]
        U[i + 1, i] = np.conj(U[i, i + 1])
    return D(td), U, D((basis, td[1], td[2]))


def size_order(M):
    e, V = np.linalg.eigh(M)
    o = np.argsort(abs(e))
    return e[o], V[:, o]


def solve(Md, B):
    """the matrix with the balances of B and the masses of Md: one norm for each generation"""
    e = size_order(Md)[0]
    t = sum(e), e[0]*e[1] + e[0]*e[2] + e[1]*e[2], np.prod(e)
    def f(d):
        A = B*np.outer(d, d)
        return [np.trace(A)/t[0] - 1, (np.trace(A)**2 - np.trace(A@A))/2/t[1] - 1,
                (np.linalg.det(A) - t[2])/(abs(t[2]) + 1e-12)]
    d = fsolve(f, (0.94, 1, 1), xtol=1e-13)
    return B*np.outer(d, d), d


OWN = None


def out(basis_counts=False, scale=1.008112652851341, **k):
    """the numbers that are compared: ratios at 2 GeV in our scheme, and the mixing"""
    global OWN
    Md, Mu, B = matrices(**k)
    A = Md if basis_counts else solve(Md, B)[0]
    T = np.diag([1, 1, sqrt(scale)])
    d, u = size_order(Md)[0], size_order(Mu)[0]
    V = size_order(T@Mu@T)[1].conj().T@size_order(A)[1]
    a = lambda x: degrees(np.angle(x))
    p1 = a(-V[1, 0]*np.conj(V[1, 2])/(V[2, 0]*np.conj(V[2, 2])))
    p2 = a(-V[2, 0]*np.conj(V[2, 2])/(V[0, 0]*np.conj(V[0, 2])))%360
    p3 = a(-V[0, 0]*np.conj(V[0, 2])/(V[1, 0]*np.conj(V[1, 2])))
    r = dict(ud=abs(u[0]/d[0])*our('m_u/m_d')/0.4557, sd=abs(d[1]/d[0]), cs=abs(u[1]/d[1])*our('m_c/m_s')/11.784,
             bs=abs(d[2]/d[1]), tb=abs(u[2]/d[2]), Vus=abs(V[0, 1]), Vcb=abs(V[1, 2]), Vub=abs(V[0, 2]),
             Vcs=abs(V[1, 1]), tdts=abs(V[2, 0]/V[2, 1]), s2=sin(2*radians(p1)), p1=p1, p2=p2, p3=p3,
             J=float((V[0, 1]*V[1, 2]*np.conj(V[0, 2])*np.conj(V[1, 1])).imag), mu=abs(u[0])*144.0706,
             md=abs(d[0])*144.0706, V=V)
    if OWN is None:
        OWN = 1
        o = out()
        ud = our('m_u/m_d')
        OWN = ud/o['ud'], our('m_c/m_s')/o['cs'], our('m_b/m_s')/o['bs'], our('m_s/m_ud')*(1 + ud)/2/o['sd']
    if OWN != 1:
        r['ud'] *= OWN[0]
        r['cs'] *= OWN[1]
        r['bs'] *= OWN[2]
    r['s_ud'] = 2*r['sd']/(1 + r['ud'])
    return r


def pull2(x):
    """phi_2 from its published ranges at 1, 2, and 3 sigma"""
    X = [75.483, 78.021, 80.743, 83.794, 87.486, 92.841, 106.51]
    Y = [-3, -2, -1, 0, 1, 2, 3]
    if x > X[-1]:
        return 3 + (x - 106.51)/13.7
    return float(np.interp(x, X, Y)) if x >= X[0] else -3 - (75.483 - x)/2.54


wrap = lambda d: (d + 180)%360 - 180
PUB = dict(Vus=(0.22431, 0.00085), Vcb=(0.0407, 0.0013), Vub=(0.00389, 0.00016), s2=(0.7101, 0.0142),
           p3=(63.239, 2.27))
LAT = dict(ud=(0.477, 0.015), sd=(20.14, 0.13), cs=(11.747, 0.030), bs=(53.92, 0.12))
TDTS = 0.2070, 0.0032
LAST = dict(Vus=(0.224357, 0.000887), Vcb=(0.041994, 0.000772), Vub=(0.0038887, 0.0001584),
            s2=(0.719516, 0.0114), p3=(63.239, 2.27))


def five(o, D=PUB):
    return sum(((wrap(o[k] - m) if k == 'p3' else o[k] - m)/e)**2 for k, (m, e) in D.items())


def light2(o, ud, sud):
    """m_u/m_d and m_s/m_ud, which are independent; m_s/m_d follows from both"""
    return ((o['ud'] - ud[0])/ud[1])**2 + ((o['s_ud'] - sud[0])/sud[1])**2


def twelve(o):
    return five(o) + ((o['tdts'] - TDTS[0])/TDTS[1])**2 + pull2(o['p2'])**2 + light2(o, (0.477, 0.015),
            (27.29, 0.09)) + ((o['cs'] - 11.747)/0.030)**2 + ((o['bs'] - 53.92)/0.12)**2


def latest(o):
    return five(o, LAST) + ((o['tdts'] - TDTS[0])/TDTS[1])**2 + ((o['p2'] - 85.5)/(11.81 if o['p2'] > 85.5
            else 4.73))**2 + light2(o, (0.4773, 0.0149), (27.287, 0.0386)) + (lambda a,
            b: (a*a + b*b - 0.8*a*b)/(1 - 0.16))((o['cs'] - 11.739)/0.0314, (o['bs'] - 53.92)/0.12)
