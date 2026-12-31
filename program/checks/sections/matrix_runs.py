"""matrix_runs: one factor of the quarks' matrices left free at a time, against every value of the two lists, by
the measurements' uncertainties alone.
"""
from math import hypot, pi, sqrt

import numpy as np
from scipy.optimize import fsolve

from ours import base, C, chain


h_ = hypot
p = base()
OWN = C.center_of(p)
L, LC = dict(C.LATEST), list(C.LATEST_CORR)
OE = C.uncertainty()


def data(k, ch):
    return C.PUBLISHED[k][:2] + tuple(ch[k]) + C.PUBLISHED[k][5:] if ch and ch.get(k) else C.PUBLISHED[k]


keep = {n: [k for k in C.COUNTED if OE[k] <= C.sigma(data(k, ch), OWN[k])]
        for n, ch in (('latest', L), ('published', None))}


def total(o, n):
    ch, co = (L, LC) if n == 'latest' else (None, None)
    return C.chi2_of(o, ch, co, tuple(k for k in C.PUBLISHED if k not in keep[n]))['chi2']


T0, R0, P0 = chain._texture, chain.quark_ratios, chain.STEP_WEIGHT
S0_ = dict(all=1.0, label=1.0, top=1.0, down=1.0, phase=1.0, x=-1.0, m=0.0)
S = dict(S0_)
WAYS = list(chain.QUARK)


def tex(t1=0.0, **k):
    Mu, Md = T0(t1, top_string=8/9*S['top'], hop=(pi/2*S['phase'], pi/6), **k)
    f = S['all']
    Mu, Md = np.array(Mu), np.array(Md)
    for M, a in ((Mu, 1.0), (Md, S['down'])):
        for i, j in ((0, 1), (1, 0)):
            M[i, j] *= f*S['label']*a
        for i, j in ((1, 2), (2, 1)):
            M[i, j] *= f
    return Mu, Md


def ratios(top_scale=1.0, **k):
    Mu, Md = chain.texture(S['m'], **k)
    T = np.diag([1, 1, sqrt(top_scale)])
    Mu = T@Mu@T
    d, _ = chain.by_size(Md)
    u, Uu = chain.by_size(Mu)
    B = chain.texture(S['x'], **k)[1]
    f = lambda x: np.log(chain.by_size(B*np.outer(np.exp(x), np.exp(x)))[0]/d)
    n = np.exp(fsolve(f, [-0.05, 0, 0], xtol=1e-13))
    return u, d, Uu.conj().T@chain.by_size(B*np.outer(n, n))[1]


chain._texture, chain.quark_ratios = tex, ratios


def run(**k):
    S.update(S0_)
    chain.QUARK[:] = k.pop('ways', WAYS)
    S.update(k)
    o = C.center_of(chain.Point(near=p))
    chain.QUARK[:] = WAYS
    return np.array([total(o, 'latest'), total(o, 'published')])


b = run()
Q = {'ours': list(b)}
for k, h in (('all', 1e-3), ('label', 1e-3), ('top', 8e-3), ('down', 3e-3), ('phase', 8e-3), ('x', 0.06)):
    x0 = -1.0 if k == 'x' else 1.0
    a, z = run(**{k: x0 - h}), run(**{k: x0 + h})
    q = (a + z - 2*b)/2/h/h
    g = (z - a)/2/h
    m = -g/2/q
    Q[k] = dict(latest=[m[0], 1/sqrt(q[0]), g[0]**2/4/q[0]], published=[m[1], 1/sqrt(q[1]), g[1]**2/4/q[1]])
r = sqrt(64/63)
Q['alternatives'] = {n: list(run(**k) - b) for n, k in (('7/16, the down members', dict(down=r)),
                                                  ('-1/9 in the masses', dict(m=-1/9)),
                                                  ('-1/9 and -8/9', dict(m=-1/9, x=-8/9)),
                                                  ('-8/9', dict(x=-8/9)), ('6.08', dict(down=sqrt(6.08/6))),
                                                  ('0.4425', dict(label=sqrt(4/9/0.4425))),
                                                  ('1.494', dict(label=1.494/1.5)),
                                                  ('1.506', dict(label=1.506/1.5)),
                                                  ('one way more', dict(ways=[86, 1134, 4482])))}
chain.STEP_WEIGHT = 1.0
b1 = run()
a, z = run(all=1.0), run(all=1.004)
y = run(all=1.002)
q = (a + z - 2*y)/2/0.002**2
g = (z - a)/2/0.002
m = 0.002 - g/2/q
Q['g = 1'] = dict(latest=[m[0], 1/sqrt(q[0]), b1[0] - b[0]], published=[m[1], 1/sqrt(q[1]), b1[1] - b[1]])
a, z, y = b1, run(label=1.004), run(label=1.002)
q = (a + z - 2*y)/2/0.002**2
g = (z - a)/2/0.002
m = 0.002 - g/2/q
Q['g = 1, first steps'] = dict(latest=[m[0], 1/sqrt(q[0]), g[0]**2/4/q[0]],
                                  published=[m[1], 1/sqrt(q[1]), g[1]**2/4/q[1]])
chain._texture, chain.quark_ratios, chain.STEP_WEIGHT = T0, R0, P0
Q20 = Q
