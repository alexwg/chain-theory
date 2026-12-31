"""Sec. S33 (Inflation), p:condensation-end: the units go on at slow roll's pace from where a unit frees H, and the
horizon keeps the heat that they become.
"""
import math

from scipy.integrate import solve_ivp
from scipy.optimize import brentq

from ours import chain, CLOSED
from ledger import close, row
from plateau import AS0, JEND, KT, MPR, roll


class Paced(chain.Perturbations):
    """a canonical roll down to where one unit frees H, then slow roll's pace on V and heat, until 1% of the
    energy is still in the field"""
    def __init__(self, left=0.01):
        self.left, self.jend = left, JEND
        self.He, self.T = CLOSED['H_end']/MPR, CLOSED['T_end']/MPR
        self.H0 = brentq(lambda h: self.background(h) - self.He, 0.9*self.He, 1.6*self.He, xtol=1e-15,
                         rtol=1e-9)
        self.background(self.H0)
    def background(self, H0):
        V0, mu = 3*H0*H0, H0*math.sqrt(JEND)/math.pi
        r = chain.Perturbations.__new__(chain.Perturbations)
        r.He, r.T, r.jend, r.H0 = self.He, self.T, JEND, H0
        r.background(H0)
        V, dV = lambda p: V0*(1 - (mu/p)**2), lambda p: 2*V0*mu**2/p**3
        self.mu, self.V0 = mu, V0
        self.s, self.dV = r.s, r.dV
        # a unit's energy in a horizon, less H
        def frees(N):
            phi, _, log_h = r.s.sol(N)
            return 4*math.pi/3/math.exp(log_h)**3*V0*JEND/((phi/mu)**2*JEND)**2 - math.exp(log_h)
        # the energy of motion is heat from here on
        self.Nc = brentq(frees, r.N1 - 30, r.N1 - 1e-3)
        p, u, h = map(float, r.s.sol(self.Nc))
        # dphi/dN = -V'/3H^2 and drho/dN = -4 rho - V' dphi/dN, run in q = -phi
        def rhs(q, y):
            h2 = (V(-q) + y[1])/3
            dN = 3*h2/dV(-q)
            return [dN, -4*y[1]*dN + dV(-q)]
        end = lambda q, y: V(-q) - self.left*(V(-q) + y[1])
        turn = lambda q, y: V(-q) - y[1]
        end.terminal = True
        s = solve_ivp(rhs, (-p, -mu*(1 + 1e-9)), [0.0, 0.5*u*u*math.exp(2*h)], events=[end, turn], rtol=1e-10,
                      atol=1e-16, method='LSODA')
        q = -s.t_events[0][0]
        t = -s.t_events[1][0]
        self.turn, self.stop, self.tail = (t/mu)**2, (q/mu)**2, s.y_events[0][0][0]
        self.gap = self.tail - s.y_events[1][0][0]
        self.N1 = self.Nc + self.tail
        return math.sqrt((V(q) + s.y_events[0][0][1])/3)


r = Paced()
q = r.spectrum(KT)
b = roll().spectrum(KT)['A']
A = q['A']/b*AS0/chain.KNOWN
row('condensation-end', 'from where a unit frees H to the end, e-folds', '0.16', r.tail)
row('condensation-end', 'units left where the expansion turns, over j_end', '1.95', r.turn)
row('condensation-end', 'from the turn to the heat, e-folds', '1.3e-4', r.gap)
row('condensation-end', 'units left when all but 1% is heat', '1.01', r.stop)
row('condensation-end', "the pivot's H over the end's", '1.012', q['H'])
row('condensation-end', 'e-folds to the pivot', '54.39', q['N'])
row('condensation-end', 'A_s at that pace', '2.081', A, within=1.1, note='on the edge between 2.080 and 2.081')
# Planck 2018, ln(10^10 A_s) = 3.044(14)
AP = math.exp(3.044)/10
EP = 0.014*AP
row('condensation-end', 'the same row, sigma', '-0.6', (A - AP)/EP)
row('condensation-end', 'the same row, percent', '-0.9%', A/AP - 1)
close()
