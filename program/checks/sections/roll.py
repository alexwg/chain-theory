"""roll: a canonical roll on V0 f(phi/mu) with an end that is chosen, on the program's own mode equation; H at
the end is that of the closings.
"""
import math

from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq

from ours import chain, CLOSED
from plateau import AS0, JEND, KT, MPR, roll


class Any(chain.Perturbations):
    """V = V0 f(x), x = phi/mu, mu = H0 sqrt(jend)/pi. stop(eps, x, N) is negative once it is over; back:
    e-folds taken off after that"""
    def __init__(self, f, df, xe=1.0, eps1=False, back=0.0, jend=JEND, muH=None, after=0.0, heat=1.0):
        self.f, self.df, self.xe, self.eps1 = f, df, xe, eps1
        self.back, self.jend, self.muH, self.after = back, jend, muH, after
        self.He, self.T = CLOSED['H_end']/MPR, heat*CLOSED['T_end']/MPR
        self.H0 = brentq(lambda h: self.background(h) - self.He, 0.8*self.He, 2.5*self.He, xtol=1e-15,
                         rtol=1e-9)
        self.background(self.H0)
    def background(self, H0):
        V0 = 3*H0*H0
        mu = (self.muH or 1.0)*H0*math.sqrt(self.jend)/math.pi
        self.mu = mu
        V, dV = lambda p: V0*self.f(p/mu), lambda p: V0*self.df(p/mu)/mu
        if not hasattr(self, 'x0'):
            g = lambda x: mu*mu*quad(lambda y: self.f(y)/self.df(y), max(self.xe, 1.0001), x, limit=400)[0]
            hi = 2.0
            while g(hi) < 70:
                hi *= 1.5
            self.x0 = brentq(lambda x: g(x) - 70, hi/1.5, hi)
        p0 = self.x0*mu
        u0 = -dV(p0)/V(p0)
        rhs = lambda N, y: [y[1], -(3 - 0.5*y[1]**2)*y[1] - dV(y[0])*math.exp(-2*y[2]), -0.5*y[1]**2]
        ev = (lambda N, y: 1 - 0.5*y[1]**2) if self.eps1 else lambda N, y: y[0] - mu*self.xe*(1 + 1e-12)
        ev.terminal, ev.direction = True, -1
        s = solve_ivp(rhs, (0, 400), [p0, u0, 0.5*math.log(V(p0)/(3 - 0.5*u0*u0))], events=ev, rtol=1e-10,
                      atol=1e-13, dense_output=True, max_step=0.5, method='DOP853')
        self.s, self.N1, self.dV = s, s.t[-1] - self.back, dV
        return math.exp(s.sol(self.N1)[2])
    def out(self, known=True):
        q = self.spectrum(KT)
        return q['A']*1e9/_fac(known), q['n'], q['H'], q['N']


_f = {}


def _fac(known):
    if 'b' not in _f:
        _f['b'] = roll().spectrum(KT)['A']*1e9/AS0
    return _f['b']*(1 if known else chain.KNOWN)


def power(p, **k):
    return Any(lambda x: 1 - x**(-p), lambda x: p*x**(-p - 1), **k)
