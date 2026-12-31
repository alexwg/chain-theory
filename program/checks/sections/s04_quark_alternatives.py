"""The alternatives for the quarks that Secs. S1, S3, S4, and S6 name: the mass matrices (eq:texture) with one factor
changed, against the latest values.
"""
from math import pi, sqrt

import numpy as np
from scipy.optimize import fsolve

from ledger import bound, close, row
from ours import chain
from rules import O, P


SCL = float(P.top_scale)
base = None


def texture(t1=0.0, w=(6, 3, 1), label=1.5, top=8/9, share=79/172, openstep=False, masscolors=False,
            hop=(pi/2, pi/6), weight=chain.STEP_WEIGHT):
    s = np.array((85, 1125, 4455))/1125
    cr = (9/4)**np.array([2, 2, 3])
    exchange = 1/sqrt(6)
    wu = 1, 3, 1
    od, ou = np.array([t1, 1, 3.0]), np.array([1, 1, 3.0])
    Md, Mu = np.zeros((3, 3), complex), np.zeros((3, 3), complex)
    for i in range(3):
        Md[i, i] = od[i]*s[i]**2*(w[i] if masscolors else 1)
        Mu[i, i] = share*ou[i]*(cr[i]*s[i])**2*(wu[i] if masscolors else 1)
    for i, (fd, fu) in enumerate(((label, label), (1.0, top))):
        kd, ku = (sqrt(abs(od[i]*od[i + 1])), sqrt(ou[i]*ou[i + 1])) if openstep else (1, 1)
        Md[i, i + 1] = Md[i + 1, i] = s[i]*s[i + 1]*sqrt(w[i]*w[i + 1])*exchange*fd*weight*kd
        Mu[i, i + 1] = share*cr[i]*cr[i + 1]*s[i]*s[i + 1]*sqrt(wu[i]*wu[i
                + 1])*exchange*fu*np.exp(1j*hop[i])*weight*ku
        Mu[i + 1, i] = np.conj(Mu[i, i + 1])
    return Mu, Md


def values(solve=True, balance=-1.0, **k):
    T = np.diag([1, 1, sqrt(SCL)])
    Mu, Md = texture(0.0, **k)
    Mu = T@Mu@T
    d, _ = chain.by_size(Md)
    u, Uu = chain.by_size(Mu)
    B = texture(balance, **k)[1]
    if solve:
        f = lambda x: np.log(chain.by_size(B*np.outer(np.exp(x), np.exp(x)))[0]/d)
        n = np.exp(fsolve(f, [-0.05, 0, 0], xtol=1e-13))
        B = B*np.outer(n, n)
    V = Uu.conj().T@chain.by_size(B)[1]
    p = chain.triangle(V)
    A = abs(V)
    return dict(ud=u[0]/d[0], s_ud=2*d[1]/(u[0] + d[0]), cs=u[1]/d[1], bs=d[2]/d[1], Vus=A[0, 1], Vcb=A[1, 2],
                Vub=A[0, 2], Vud=A[0, 0], Vcd=A[1, 0], Vcs=A[1, 1], ratio=A[2, 0]/A[2, 1], phi1=p[4], phi2=p[1],
                phi3=p[2], mu=u[0], md=d[0])


# what the clouds do to the four ratios
B0 = values()
FIX_ = {k: O[k]/B0[k] for k in ('ud', 's_ud', 'cs', 'bs')}
LAT = dict(ud=(0.4773, 0.0149), s_ud=(27.287, 0.0386), cs=(11.739, 0.0314), bs=(53.92, 0.12),
           Vus=(0.224357, 0.000887), Vcb=(0.041994, 0.000772), Vub=(0.0038887, 0.0001584), phi1=(0.719516, 0.0114),
           phi3=(63.239, 2.27), ratio=(0.2070, 0.0032))


def chi(D=LAT, **k):
    o = values(**k)
    r = sum(((o[n]*FIX_.get(n, 1) - m)/e)**2 for n, (m, e) in D.items())
    x = o['phi2']
    a, b = ((o[n]*FIX_[n] - D[n][0])/D[n][1] for n in ('cs', 'bs'))  # their errors are correlated at 0.40
    return r + ((x - 85.5)/(11.81 if x > 85.5 else 4.73))**2 + (a*a + b*b - 0.8*a*b)/0.84 - a*a - b*b


row('count-beside-chance', '|V_us| with three finds', '0.170', values(w=(3, 3, 1))['Vus'])
row('count-beside-chance', '|V_us| with nine', '0.263', values(w=(9, 3, 1))['Vus'])
row('count-beside-chance', '|V_cb| with the open colors in the steps', '0.071',
    values(solve=False, openstep=True)['Vcb'], some=0.05)
row('count-beside-chance', "the down quark's mass then over its own", '0',
    values(solve=False, openstep=True)['md']/B0['md'], some=1)
row('count-beside-chance', "m_b/m_s with the measurements' colors in the masses", '17',
    values(masscolors=True, solve=False)['bs'])
x = chi()
bound('fixed-unfixed',
      "500 over the chi-squared without the top's string factor, the latest data (above 500)", '1',
      500/chi(LAT, top=1.0),
      note='a bound: %.0f, eleven of them'%chi(LAT, top=1.0))
row('record-instances', 'the twelve values', '8.1', x + ((O['tb'] - 59.5)/0.6)**2, some=0.01)
y = chi(balance=0.0)
bound('record-instances', "190 over the chi-squared of the count on one slot's space (more than 190)", '1',
      190/y, note='a bound: %.0f'%y)
bound('record-instances', '190 over the same (above 190)', '1', 190/y, note='a bound: %.0f'%y)
close()
