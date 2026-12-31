"""solution: the couplings and the masses, solved together.

They depend on one another. The quarks' masses need alpha_s, the vev needs the top and the Higgs boson, and the
couplings need them all. A Solution repeats its rounds until nothing changes. Three conditions hold at the bit scale
(eq:tick): alpha_s = 2 alpha (eq:alphas), the weak angle (eq:weak), and lambda = 0 (eq:lambdaH).

The bit scale M_a is set in one of three ways:
  Solution()                  by the light of the electron (eq:lightG). It has no error, and alpha_s follows. All
                              values of the paper are computed so, unless it says otherwise.
  Solution(scale='lattice')   by color: Lambda3/m_N is that of lattice QCD, and M_a follows. The paper takes this as a
                              test (Sec. Gravity).
  Solution(Ma=...)            any other scale.
"""
from math import exp, log, pi, sqrt

import numpy as np
from scipy.optimize import brentq

from . import borrowed, decays, masses, neutrinos
from .borrowed import given
from .counts import LEPTON, PROTON, QUARK, V_COUNT
from .gravity import BIT_SCALE, newton
from .masses import MUON, Photon, weak_cloud
from .mixing import quark_ratios
from .register import HELD, OWN, PLACE, held, out
from .running import (K1, QCD, V_FIT, alpha_msbar, flavor_step, hadrons_run, higgs_gamma, inverse_alphas,
                      leptons_run, log_over_lambda3, pole_over_msbar, run_qcd, run_sm, step_a_up, step_m,
                      tick_angle, top_threshold)
from scipy.integrate import quad


UNIT = (QUARK[1]/LEPTON[0])**2  # m_e times this is the unit of the quarks' mass matrices, 144.1 MeV
CLOSE = 3e-9  # the largest relative change in the last round
# where the rounds start: M_Z, M_W, m_H, and m_t over v, the weak angle, alpha_s, the hadrons' share, the bit scale
START = dict(MZ=0.35, MW=0.33, Mh=0.5, Mt=0.7, s2=0.25, alpha_s=0.12, dhad=0.03, Ma=1e22)
MOVING = ('alpha_s', 'dhad', 'mc', 'mb', 'mt', 'Mt', 'Mh', 'MZ', 'MW', 'v', 'G', 's2')  # what a round changes
# the charge of each quark, and the number of flavors in which its mass is quoted
QUOTED = {'u': (2/3, 4), 'd': (1/3, 4), 's': (1/3, 4), 'c': (2/3, 4), 'b': (1/3, 5)}


class Solution:
    """every value that depends on the scale, in units of m_e.

    shift: {name: change}, which moves a borrowed number or the end of a series, for our own uncertainties
    mb, top: a mass of the bottom quark or a pole mass of the top in the place of ours
    near: another solution to start from, which saves rounds
    """

    def __init__(self, scale='light', Ma=None, shift=None, mb=None, top=None, near=None):
        self.scale = 'given' if Ma is not None else scale
        self.fixed_Ma = Ma if Ma is not None else BIT_SCALE if scale == 'light' else None
        self.shift, self.fixed_mb, self.fixed_top, self.near = shift or {}, mb, top, near
        self.solve()
        self.finish()

    def shifted(self, name):
        """the change of one borrowed number. The error of the nucleon enters twice, with opposite signs: in
        Lambda3/m_N, and in the scale at which the polarization of lattice QCD is taken."""
        n = self.shift.get('nucleon', 0.0)
        also = {'lattice': -n, 'hadrons': given.hvp_slope*n}
        return self.shift.get(name, 0.0) + also.get(name, 0.0)
    # --- the lattice's unit, and our own light quarks in it ---------------------------------------------------

    def flow(self):
        """converts m_e into the lattice's unit 1/sqrt(8 t0): a mass M is M*flow() in that unit. The mass of the
        nucleon, at our own light quarks, gives the conversion."""
        return given.mN_t0*(1 + self.shift.get('nucleon', 0.0))*(1 + self.bend)/PROTON

    def steps(self, name):
        """the change of a borrowed entry from the light quarks of its lattice to our own: (by m_ud, by m_s)."""
        point, by_ud, by_s = borrowed.CARRY[name]
        return tuple(x*(own/there - 1) for x, own, there in zip((by_ud, by_s), self.own,
                borrowed.quarks_at(point)))

    def carried(self, name):
        """the factor that carries a borrowed entry to our own light quarks."""
        return 1 + sum(self.steps(name))

    def f_pi(self):
        """the pion's decay constant."""
        return given.fpi_t0*(1 + self.shifted('unit'))/self.flow()
    # --- the rounds -------------------------------------------------------------------------------------------

    def begin(self):
        """the values at the start: START, or those of another solution."""
        n = self.near
        if n:
            for name in MOVING + ('dlep', 'up', 'm_tau'):
                setattr(self, name, getattr(n, name))
            self.Ma = self.fixed_Ma or n.Ma
        else:
            self.v, self.G, self.up = V_COUNT, V_COUNT/V_FIT, np.array([1.0, 1.0])
            for name, x in START.items():
                setattr(self, name, x*(self.v if name in ('MZ', 'MW', 'Mh', 'Mt') else 1))
            self.Ma = self.fixed_Ma or START['Ma']
            u, d, _ = quark_ratios()
            self.mc, self.mb, self.mt = u[1]*UNIT, 0.6*d[2]*UNIT, self.Mt
            self.m_tau = out('m_tau', masses.tau())
            self.dlep = leptons_run(self.MZ, (1.0, MUON, self.m_tau))
        self.m_tau = HELD.get('m_tau', self.m_tau)
        self.u, self.d, self.V = quark_ratios()
        self.bend, self.own, self.s2_for_Z = 0.0, None, self.s2
        self.counted_vev = V_COUNT  # the vev as all others take it; it changes only where a value of v is held

    def solve(self):
        """rounds until nothing changes. Where the scale is given, the last rounds are combined to speed this up
        (Anderson's mixing)."""
        self.begin()
        slope, before, reached, changes = None, None, [], []
        for rounds in range(40):
            used = np.log([getattr(self, name) for name in MOVING])
            self.strong_coupling()
            self.photon_and_quarks()
            slope = self.meet_at_the_bit(slope)
            self.poles()
            self.dlep = leptons_run(self.MZ, (1.0, MUON, self.m_tau))
            if not self.fixed_Ma:
                now = np.array([self.Mh/self.G, self.s2, self.MZ, self.mt, self.mb, self.dhad, self.alpha_s,
                                log(self.Ma)])
                if before is not None and max(abs(now/before - 1)) < 1e-7:
                    break
                before = now
                continue
            z = np.log([getattr(self, name) for name in MOVING])
            r = z - used
            if max(abs(r)) < CLOSE:
                break
            reached, changes = (reached + [z])[-5:], (changes + [r])[-5:]
            if len(changes) > 1 and max(abs(r)) < 0.02:
                dr, dz = (np.diff(np.array(a), axis=0).T for a in (changes, reached))
                for name, x in zip(MOVING, np.exp(z - dz@np.linalg.lstsq(dr, r, rcond=1e-10)[0])):
                    setattr(self, name, float(x))
                self.dlep = leptons_run(self.MZ, (1.0, MUON, self.m_tau))
        self.rounds, self.slope = rounds + 1, slope
        self.lam3 = self.q.mc/exp(log_over_lambda3(self.q.a3c))  # Lambda3; for scale='lattice', the input
        self.lam3_mN = self.lam3/PROTON

    def strong_coupling(self):
        """QCD at the masses of this round, from alpha_s where the scale is given, and otherwise from the Lambda3 of
        lattice QCD, with the nucleon carried to our own light quarks by the lattice's sigma terms."""
        at = self.mc, self.mb, self.mt, self.MZ
        if self.fixed_Ma:
            q = QCD(*at, alpha_s=self.alpha_s)
            # at the start, the coupling can be too strong to reach the proton; at the solution, a3c is 0.13
            while q.a3c > 0.15:
                self.alpha_s *= 0.97
                q = QCD(*at, alpha_s=self.alpha_s)
        else:
            lam3 = given.lam3_t0/given.t0_star/given.mN_t0*PROTON*(1 + self.shifted('lattice'))
            q = QCD(*at, lam3=lam3/(1 + self.bend))
        self.q, self.alpha_s = q, q.alpha_s
        self.inv5 = (alpha_msbar(self.dlep, self.dhad, self.MZ, self.MW, self.alpha_s/pi) + given.alpha_two
                     + self.shifted('inv_alpha'))

    def photon_and_quarks(self):
        """the running of the photon, the clouds of the quarks, their masses from the counts, and the hadrons'
        share."""
        q = self.q
        self.photon = Photon(q, self.inv5, self.MZ, self.MW, self.m_tau, 0.9*PROTON, 1.6*self.Mt)
        self.quark_clouds()
        self.b_at_top = self.mb*run_qcd(q.a5b, q.mb, self.Mt, 5)[1]
        self.u, self.d, self.V = quark_ratios(self.top_scale)
        self.at_proton = masses.mass_over_count(q.a(PROTON))*(1 + self.shifted('quark'))*flavor_step(q.a4c, 3)
        self.step_to_five = flavor_step(q.a5b, 4)
        u, d, w, given_as = self.u, self.d, self.weak, self.held_quarks()
        self.mc = brentq(lambda m: u[1]*w['c']*self.light(m, 'c')*given_as['c'] - m, 0.5*self.mc, 2*self.mc)
        self.mb = brentq(lambda m: d[2]*w['b']*self.light(m, 'b')*given_as['b'] - m, 0.6*self.mb, 1.6*self.mb)
        ms = self.quark_mass('s', borrowed.TWO_GEV/self.flow())*given_as['s']
        # our m_ud and m_s in the lattice's unit
        self.own = (ms/(self.light_ratio()*given_as['s_ud'])*self.flow(), ms*self.flow())
        self.bend = sum(x*(own/there - 1) for x, own, there in
                        zip((given.sigma_ud, given.sigma_s), self.own, borrowed.quarks_at('rqcd')))
        self.mt = self.top_from_bottom(self.fixed_mb or self.mb)
        series = pole_over_msbar(q.a6t)
        if self.fixed_top:
            self.Mt = self.fixed_top
            self.mt = self.Mt/series
        else:
            own = self.mt*(series + 4/9/(pi*self.photon.inv(self.mt)))*(1 + self.shifted('top'))
            self.Mt = out('m_t', own)
            self.mt *= self.Mt/own
        self.dhad = hadrons_run(q, self.MZ, sum(self.steps('hvp')), self.bend) + self.shifted('hadrons')
        # the top's Yukawa coupling at m_H: its counted mass, carried by QCD and the photon, over the counted vev
        self.yt_higgs = (sqrt(2)*self.mt*run_qcd(q.a6t, self.mt, self.Mh, 6)[1]
                         * exp(-self.photon.lnm(self.Mh, self.mt, 2/3))/self.weak_top/self.counted_vev)

    def held_quarks(self):
        """where a value of m_s, m_s/m_ud, m_c/m_s, or m_b/m_s is held, the held value over our own, for the masses of
        s, c, and b, and for the ratio of s to the light quarks."""
        if not held('m_s', 'm_s/m_ud', 'm_c/m_s', 'm_b/m_s'):
            return dict(s=1.0, c=1.0, b=1.0, s_ud=1.0)
        mu = PLACE.get('quarks', borrowed.TWO_GEV/self.flow())
        r, ms = self.quark_mass_ratios(mu), self.quark_mass('s', mu)
        s, s_ud, cs, bs = (HELD.get(name, own)/own for name, own in (
            ('m_s', ms), ('m_s/m_ud', r['s_ud']), ('m_c/m_s', r['cs']), ('m_b/m_s', r['bs'])))
        return dict(s=s, c=s*cs, b=s*bs, s_ud=s_ud)

    def ratios_for_others(self):
        """the ratios of the quarks' masses at 2 GeV, with held values in the place of ours."""
        r = self.quark_mass_ratios(PLACE.get('quarks', borrowed.TWO_GEV/self.flow()))
        if held('m_s/m_ud', 'm_c/m_s', 'm_b/m_s'):
            r.update({k: HELD.get(name, r[k]) for name, k in (('m_s/m_ud', 's_ud'), ('m_c/m_s', 'cs'),
                    ('m_b/m_s', 'bs'))})
            r['sd'] = r['s_ud']*(1 + r['ud'])/2
        if held('m_t'):  # our own m_t follows from the m_b that the others take
            r['tb'] *= HELD['m_t']/OWN['m_t']
        return r

    def light(self, mu, name):
        """the running mass of a quark at mu over its count: QCD and the photon from the scale of the count to mu."""
        charge, flavors = QUOTED[name]
        out = UNIT*self.at_proton*self.q.carry(PROTON, mu, flavors)
        return out*(self.step_to_five if flavors == 5 else 1.0)*exp(self.cloud(charge, mu))

    def quark_mass(self, name, mu):
        """the running MS-bar mass at mu: u, d, s, c in four flavors, b in five."""
        count = {'u': self.u[0], 'd': self.d[0], 's': self.d[1], 'c': self.u[1], 'b': self.d[2]}[name]
        return count*self.weak[name]*self.light(mu, name)

    def light_ratio(self):
        """m_s over the mean of the two light quarks."""
        return self.quark_mass_ratios(borrowed.TWO_GEV/self.flow())['s_ud']

    def quark_mass_ratios(self, mu):
        """the ratios as lattice QCD quotes them, at mu, and m_t/m_b at m_t."""
        u, d, w = self.u, self.d, self.weak
        photon = exp(self.cloud(2/3, mu) - self.cloud(1/3, mu))
        r = dict(ud=u[0]/d[0]*photon*w['u']/w['d'], sd=d[1]/d[0]*w['s']/w['d'],
                 cs=u[1]/d[1]*photon*w['c']/w['s'], bs=d[2]/d[1]*w['b']/w['s'])
        r['s_ud'] = 2*r['sd']/(1 + r['ud'])
        to_top = exp(self.photon.lnm(self.Mh, self.mt, 2/3) - self.photon.lnm(self.Mh, self.mt, 1/3))
        r['tb'] = u[2]/self.top_scale/(d[2]*self.b_at_higgs)*to_top*self.weak_top_bottom
        return r

    def quark_clouds(self):
        """the photon clouds of the quarks, by where each ends, and their weak clouds (tab:cloudends). The photon
        clouds of u, d, s, c, and b end at m_p, the lowest pole that their charge meets, and that of the top at m_H,
        because its charge meets only its insertion."""
        q, photon = self.q, self.photon
        # the constant of the photon's cloud at the junction, in the same scheme as that of the gluons'
        junction = 5/(8*pi)/photon.inv(PROTON)*2/3
        self.cloud = lambda charge, m: photon.lnm(PROTON, m, charge) - junction*charge**2
        self.top_scale = exp(-photon.lnm(PROTON, self.Mh, 2/3))
        self.b_at_higgs = exp(photon.lnm(PROTON, self.Mh, 1/3) - junction/9)
        # the masses at m_H, by our own running and counts
        b = q.mb*run_qcd(q.a5b, q.mb, self.Mh, 5)[1]
        c = q.mc*run_qcd(q.a4c, q.mc, q.mb, 4)[1]/step_m(q.a5b, 4)*run_qcd(q.a5b, q.mb, self.Mh, 5)[1]
        u, d, s = (c*x/self.u[1] for x in (self.u[0], self.d[0], self.d[1]))

        def weak(m, partner, charge, isospin):
            G = self.G
            return weak_cloud(m/G, partner/G, charge, isospin, self.Mh/G, self.MW/G, self.MZ/G, self.Mh/G,
                              self.v/G, self.s2)
        up, down = (2/3, 0.5), (-1/3, -0.5)
        electron = weak(1.0, 1e-9, -1.0, -0.5)
        top, bottom = (weak(self.mt, b, *up) + given.weak_two_top,
                       weak(b, self.mt, *down) + given.weak_two_bottom)
        clouds = dict(u=weak(u, d, *up), d=weak(d, u, *down), s=weak(s, c, *down), c=weak(c, s, *up), b=bottom)
        self.weak = {k: (1 + x)/(1 + electron) for k, x in clouds.items()}  # each against the electron's
        self.weak_top, self.weak_top_bottom = (1 + top)/(1 + electron), (1 + top)/(1 + bottom)

    def top_from_bottom(self, mb):
        """m_t(m_t) from the mass of the bottom quark. QCD carries both to m_t, where their ratio is that of the
        counts. The clouds of the photon and of the weak bosons are compared at m_H, where the insertion is
        counted."""
        q, photon, mt = self.q, self.photon, self.mt
        ratio = self.u[2]/self.top_scale/(self.d[2]*self.b_at_higgs)*self.weak_top_bottom
        for _ in range(20):
            m5 = mb*run_qcd(run_qcd(q.a5b, q.mb, mb, 5)[0], mb, mt, 5)[1]
            a6 = step_a_up(run_qcd(q.a5b, q.mb, mt, 5)[0], 5)
            new = (m5/step_m(a6, 5)*exp(photon.lnm(mb, self.Mh, 1/3))*ratio*exp(photon.lnm(self.Mh, mt, 2/3)))
            if abs(new/mt - 1) < 1e-10:
                break
            mt = new
        return new

    def meet_at_the_bit(self, slope):
        """m_H, the weak angle at M_Z, and alpha_s or the bit scale, from the three conditions at the bit scale, by
        Broyden's method: the matrix of slopes is computed once and then updated."""
        apart = held('m_H', 'M_Z', 'alpha_s')
        third = self.alpha_s if self.fixed_Ma else log(self.Ma)
        x = np.array([self.Mh/self.G, self.s2, third], float)
        size = np.array([1.0, 1e-3, 1e-3 if self.fixed_Ma else 0.05])
        miss = self.miss_apart if apart else self.miss
        f, y = miss(x)
        if slope is None:
            near = self.near
            if near and not apart and bool(near.fixed_Ma) == bool(self.fixed_Ma):
                slope = near.slope.copy()
            else:
                slope = np.array([miss(x + size*np.eye(3)[i])[0] - f for i in range(3)]).T
        for _ in range(8):
            if max(abs(f)) < 1e-10:
                break
            dx = np.linalg.solve(slope, -f)
            x = x + size*dx
            f_new, y = miss(x)
            slope = slope + np.outer(f_new - f - slope@dx, dx)/(dx@dx)
            f = f_new
        self.y, self.Mh, self.s2 = y, out('m_H', x[0]*self.G), self.s2_for_Z if held('M_Z') else x[1]
        self.own_x = x
        if self.fixed_Ma:
            self.alpha_s = out('alpha_s', x[2])
        else:
            self.Ma = exp(x[2])
        return slope

    def miss_apart(self, x):
        """the same as miss, where a value of m_H, M_Z, or alpha_s is held: each condition takes its own unknown, and
        for the other two the held values."""
        used = np.array([HELD['m_H']/self.G if held('m_H') else x[0], self.s2_for_Z if held('M_Z') else x[1],
                         HELD.get('alpha_s', x[2])])
        f = [self.miss(np.where(np.arange(3) == i, x, used))[0][i] for i in range(3)]
        return np.array(f), self.miss(used)[1]

    def miss(self, x):
        """(how far a set of m_H, the weak angle, and alpha_s or ln M_a is from the three conditions; the couplings at
        the top's pole for this set). Masses are in the unit of the fits."""
        G, q, Mt, MZ = self.G, self.q, self.Mt/self.G, self.MZ/self.G
        Mh, s2, third = x
        Ma, alpha_s = (self.fixed_Ma/G, third) if self.fixed_Ma else (exp(third)/G, self.alpha_s)
        inv6, s2_full = top_threshold(self.inv5, s2, Mt, MZ, alpha_s/pi)
        s2_full += given.angle_two
        a6 = step_a_up(run_qcd(alpha_s/pi, MZ, q.mt/G, 5)[0], 5) if self.fixed_Ma else q.a6t
        g3_squared = 4*pi*pi*run_qcd(a6, q.mt/G, Mt, 6)[0]
        yt, quartic = borrowed.top_yukawa(Mt, Mh, alpha_s), borrowed.higgs_quartic(Mt, Mh)
        y = self.start(inv6, s2_full, g3_squared, yt, quartic, Mt, MZ, Mh)
        end = run_sm(y, Mt, Ma)
        inv, inv_strong, s2_bit = inverse_alphas(end)
        self.at_Ma = inv, inv_strong, s2_bit, end
        angle = tick_angle(inv, end[1], 1 + self.shifted('dress'))
        return np.array([end[6]*1e2, s2_bit - angle, (inv_strong - inv/2)/50]), y

    def start(self, inv6, s2_full, g3_squared, yt, quartic, Mt, MZ, Mh):
        """the couplings at the top's pole that give the electroweak couplings at M_Z and the counted mass of the top
        at m_H. A top that is given by its pole mass keeps the coupling of that pole."""
        want = np.array([4*pi/(inv6*(1 - s2_full))*5/3, 4*pi/(inv6*s2_full)])
        g = want*self.up
        yb2, ya2 = 2*(self.b_at_top/self.G/V_FIT)**2, 2*(self.m_tau/self.G/V_FIT)**2  # small, one loop
        for _ in range(8):
            y = np.array([g[0], g[1], g3_squared, yt**2, yb2, ya2, quartic])
            z = run_sm(y, Mt, MZ)[:2]
            g = g*want/z
            factor = 1.0
            if not self.fixed_top:
                factor = self.yt_higgs/sqrt(run_sm(y, Mt, Mh)[3])
                yt *= factor
            if max(abs(z/want - 1)) < 1e-11 and abs(factor - 1) < 1e-10:
                break
        self.up = g/want
        return np.array([g[0], g[1], g3_squared, yt**2, yb2, ya2, quartic])

    def pole_of_z(self, y_top, counted):
        """(M_Z, the vev of G_F) in the unit of the fits, from the couplings at the top's pole and the counted vev,
        which is the MS-bar vev at m_H times the electron's weak cloud (Sec. Mass)."""
        Mh, Mt = self.Mh/self.G, self.Mt/self.G
        s = run_sm(run_sm(y_top, Mt, Mh), Mh, borrowed.Q_POLE, dense=True)
        at_higgs = s.sol(2*log(Mh))
        g2, gY = at_higgs[1], 0.6*at_higgs[0]
        gz = g2 + gY
        left, right = -0.5 + gY/gz, gY/gz
        V = counted/self.G
        for _ in range(4):
            cloud = (g2/2*0.75*K1 + gz*K1*((left**2 + right**2)*0.75
                     + left*right*(1 - 3*log(gz*V*V/4/Mh**2))))
            V = counted/self.G/(1 + cloud + given.cloud_two)
        field = quad(lambda t: higgs_gamma(s.sol(2*t)), log(Mh), log(borrowed.Q_POLE), epsabs=1e-12)[0]
        V *= (1 + self.shifted('v'))*exp(-field)
        y = s.sol(2*log(borrowed.Q_POLE))
        z, v = borrowed.z_mass(y, V) + self.shifted('poles'), borrowed.vev_of_fermi(y, V)
        return z, v

    def poles(self):
        """M_Z, M_W, and the vev of G_F. The ratio of the W's mass to the Z's is that of a published fit, which
        includes the third order."""
        G, Mh, Mt = self.G, self.Mh/self.G, self.Mt/self.G
        z, v = self.pole_of_z(self.y, V_COUNT)
        self.v = out('v', G*v)
        if held('v'):
            z, v = self.pole_of_z(self.y, self.counted_vev)
            self.counted_vev *= self.v/(G*v)
        k = V_FIT/v
        w = borrowed.w_mass(Mh*k, Mt*k, self.dlep + self.dhad, self.alpha_s, z*k)/k
        self.MZ, self.MW, self.G = G*z, G*w, self.v/V_FIT
        if held('M_Z'):
            # all others use the weak angle that belongs to the held M_Z, and our own M_Z belongs to our own angle
            slope = -(1 - 2*self.s2)/(2*self.s2*(1 - self.s2))
            self.s2_for_Z += log(HELD['M_Z']/self.MZ)/slope
            own = np.where(np.arange(3) == 1, self.own_x, (self.Mh/G, self.s2, self.alpha_s))
            others = self.at_Ma
            self.MZ = G*self.pole_of_z(self.miss(own)[1], self.counted_vev)[0]
            self.at_Ma = others
        self.MZ = out('M_Z', self.MZ)

    # --- what follows from the solution -----------------------------------------------------------------------

    def finish(self):
        """the tau with the hadrons at our own light quarks, the neutrinos, and the widths."""
        self.muon, self.m_tau = MUON, out('m_tau', masses.tau(None, (self.bend,) + self.steps('hvp')))
        self.newton = newton(self.Ma)
        self.nu = neutrinos.solve(self)
        # the neutrinos' masses as all others take them, from the two splittings
        D21, D31 = (out(name, self.nu[k]) for name, k in (('dm21', 'D21'), ('dm31', 'D31')))
        self.nu_masses = self.nu['m']
        if held('dm21', 'dm31'):  # the lightest mass keeps its ratio to the larger splitting
            first = self.nu['m'][0]*sqrt(D31/self.nu['D31'])
            self.nu_masses = [first, sqrt(first**2 + D21), sqrt(first**2 + D31)]
        self.Z = decays.z_pole(self)
