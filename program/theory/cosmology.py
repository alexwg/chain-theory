"""cosmology: the end of inflation, its perturbations, the baryons and the relics, the microwave background, the later
universe, and the light elements (the paper's Secs. Inflation to Dark energy). Inflation is computed in units of the
bit scale, where all of its results are pure numbers."""
from math import cos, e, exp, log, pi, sin, sqrt

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq
from scipy.special import lambertw

from . import asymmetry, borrowed
from .borrowed import FIT_GAMMA, FIT_T, Z3, given
from .counts import HYDROGEN, PLACES, PROTON, REGISTER, UNMEASURED_ARM, WHOLE_ARM
from .gravity import G_LAMBDA, PLANCK_OVER_BIT
from .register import out

# --- the end of inflation, and what it leaves
def inflation_end():
    """the relic's mass (eq:mX), the entropy that it costs the horizon, the expansion rate at which its twelve
    placements have closed (eq:end), and the temperature of the plasma. Masses, rates, and temperatures are over
    M_a."""
    mass = 1/(UNMEASURED_ARM*WHOLE_ARM)**2
    entropy = -2*float(lambertw(-sqrt(PLACES*pi/4)*mass, -1).real)
    H = 2*pi*mass/entropy  # solves (4 pi/H^2) e^{-dS} = 12 with dS = 2 pi m_X/H
    T = (3*PLANCK_OVER_BIT**2*H**2*30/pi**2/given.g_energy)**0.25  # the energy of inflation becomes heat
    return dict(mass=mass, entropy=entropy, H=H, T=T)


def matter(share):
    """baryons per photon (eq:eta), and the mass of the relics per baryon in units of M_a (eq:OcOb). Each horizon has
    12 closings, of whose units of B - L this share is left, and 24 e^{-dS} relics. The energy turns to heat in the
    least time that quantum theory allows, and on the mean half of it is still in motion over this time (Sec.
    Inflation)."""
    end = inflation_end()
    s = 2*pi**2/45*given.g_entropy*end['T']**3*exp(-0.75*sqrt(end['H']/PLANCK_OVER_BIT))
    horizon = 4*pi/3/end['H']**3
    photons = (2*Z3/pi**2)/(2*pi**2/45*given.g_today)  # n_gamma/s today
    left = PLACES*share  # the units of B - L that are left in a horizon (eq:nBL)
    return left*given.c_sph/(horizon*s)/photons, 2*PLACES*exp(-end['entropy'])*end['mass']/(left*given.c_sph)


# Two to four percent of each perturbation are never known, which lowers A_s by 0.4(2)%, by our estimate (Sec.
# Inflation; p:perturbations-recorded)
KNOWN = 0.996


class Perturbations:
    """the perturbations of inflation's field on V = V0 (1 - mu^2/phi^2) (eq:plateau). The equation of each mode is
    solved exactly, in reduced Planck units."""

    def __init__(self):
        end = inflation_end()
        self.He, self.T = end['H']/PLANCK_OVER_BIT, end['T']/PLANCK_OVER_BIT
        # j_end = 4 pi 12^8, the count at which the plateau has its zero (eq:mend)
        self.units = 4*pi*(REGISTER**4//WHOLE_ARM**6)
        H0 = brentq(lambda h: self.background(h) - self.He, 0.99*self.He, 1.3*self.He, xtol=1e-15, rtol=1e-9)
        self.background(H0)

    def background(self, H0):
        """the motion of the field until V = 0; returns H there."""
        V0 = 3*H0*H0
        mu = H0*sqrt(self.units)/pi
        V, dV = (lambda p: V0*(1 - mu*mu/p/p)), (lambda p: 2*V0*mu*mu/p**3)
        start = (8*mu*mu*70 + mu**4)**0.25
        speed = -2*mu*mu/start**3

        def motion(N, y):
            return [y[1], -(3 - 0.5*y[1]**2)*y[1] - dV(y[0])*exp(-2*y[2]), -0.5*y[1]**2]

        def stop(N, y):
            return y[0] - mu*(1 + 1e-12)
        stop.terminal, stop.direction = True, -1
        first = [start, speed, 0.5*log(V(start)/(3 - 0.5*speed*speed))]
        self.path = solve_ivp(motion, (0, 400), first, events=stop, rtol=1e-10, atol=1e-13, dense_output=True,
                              max_step=0.5, method='DOP853')
        self.N_end, self.dV = self.path.t[-1], dV
        return exp(self.path.y[2, -1])

    def crossing(self, k_over_T):
        """(the e-folds before the end at which k = aH, ln k). k and T are taken at one time, so their ratio changes
        only with the plasma's states."""
        lnk = log(k_over_T*self.T*(given.g_entropy/given.g_today)**(1/3))
        inside = lambda N: lnk - (N - self.N_end + self.path.sol(N)[2])
        return self.N_end - brentq(inside, 5, self.N_end - 2), lnk

    def power(self, k_over_T):
        """the power of the curvature perturbation at k, followed from the vacuum deep inside the horizon to ten
        e-folds after k leaves it."""
        before, lnk = self.crossing(k_over_T)
        lnx = lambda N: lnk - (N - self.N_end + self.path.sol(N)[2])
        start = brentq(lambda N: lnx(N) - log(150.0), 0, self.N_end - 1)

        def roll(N):
            p, u, lnH = self.path.sol(N)
            eps = 0.5*u*u
            return eps, (-(3 - eps)*u - self.dV(p)*exp(-2*lnH))/u, exp(lnH), u

        def mode(N, y):
            eps, d, _, _ = roll(N)
            x2, c = exp(2*lnx(N)), 3 - eps + 2*d
            return [y[2], y[3], -c*y[2] - x2*y[0], -c*y[3] - x2*y[1]]
        eps, d, H, u = roll(start)
        a, k = exp(start - self.N_end), exp(lnk)
        R0 = 1/(sqrt(2*k)*a*abs(u))
        w = solve_ivp(mode, (start, self.N_end - before + 10), [R0, 0, -R0*(1 + d), -R0*k/a/H], rtol=1e-8,
                      atol=abs(R0)*1e-13, method='DOP853')
        return KNOWN*k**3/(2*pi**2)*(w.y[0, -1]**2 + w.y[1, -1]**2)

    def spectrum(self, k_over_T, h=0.15):
        """the amplitude A_s, the tilt n_s, its running, the ratio r that quantized gravitational waves would have,
        the e-folds before the end, H there over H at the end, and f_NL."""
        P = [log(self.power(k_over_T*exp(i*h))) for i in (-1, 0, 1)]
        N, _ = self.crossing(k_over_T)
        H = exp(self.path.sol(self.N_end - N)[2])
        tilt = 1 + (P[2] - P[0])/(2*h)
        return dict(A=exp(P[1]), n=tilt, running=(P[2] - 2*P[1] + P[0])/h**2, r=2*H**2/pi**2/exp(P[1]),
                    N=float(N), H=H/self.He, f_NL=5/12*(1 - tilt))


# --- the microwave background, and the later universe
class Sky:
    """the densities of a solution, and what they give for the microwave background as a function of t = kT/m_e at the
    time of the observation. Densities are omegas in the unit of the fits, and lengths are over c/(100 km/s/Mpc).
    later: the e-folds after the end of inflation at which the plasma's reactions begin, for our own uncertainty."""

    def __init__(self, s, later=0.0):
        Ma, neutrinos = s.Ma, s.nu_masses
        n_gamma = 2*Z3/pi**2*FIT_T**3
        rho = pi**2/15*FIT_T**4/FIT_GAMMA
        self.left = asymmetry.share_left(s, inflation_end()['T']*exp(-later))
        self.eta, relics = matter(self.left)
        self.ob = out('omega_b', self.eta*n_gamma*(HYDROGEN*PROTON)/rho)
        self.ratio = relics*Ma/(HYDROGEN*PROTON)
        self.oc = out('omega_c', self.ob*self.ratio)
        self.oL = G_LAMBDA*4*log(2)*Ma**2*(PLANCK_OVER_BIT*Ma)**2/rho  # Lambda/8 pi G
        self.neutrinos, self.N_eff = list(neutrinos), given.N_eff
        self.settle()

    @classmethod
    def of(cls, ob, oc, neutrinos, h, N_eff=None):
        """another flat universe of the same kind, from its densities, its neutrinos' masses, and H0/100."""
        s = cls.__new__(cls)
        s.ob, s.oc, s.neutrinos, s.oL, s.N_eff = ob, oc, list(neutrinos), 0.0, N_eff or given.N_eff
        s.settle()
        s.oL = h**2 - ob - oc - FIT_GAMMA - s.radiation(0.0)
        return s

    def settle(self):
        """the neutrinos' density at every redshift, the expansion rate, and the redshift of the drag."""
        Tn = (4/11)**(1/3)*(self.N_eff/3)**0.25*FIT_T
        light = FIT_GAMMA*7/8*(4/11)**(4/3)*self.N_eff/3
        x, w = np.polynomial.legendre.leggauss(48)
        x, w = 20*(x + 1), 20*w
        f = x**2/(np.exp(x) + 1)
        grid = np.linspace(0, 9.3, 200)
        table = [light*sum((w*f*np.sqrt(x*x + (m/Tn/exp(g))**2)).sum()/(7*pi**4/120) for m in self.neutrinos)
                 for g in grid]
        spline = CubicSpline(grid, table)
        self.radiation = lambda lz: float(spline(lz)) if lz < 9.3 else 3*light
        self.E = lambda lz: sqrt(self.oL + (self.ob + self.oc)*exp(3*lz)
                                 + (FIT_GAMMA + self.radiation(lz))*exp(4*lz))
        self.z_drag = borrowed.last_scattering(self.ob, self.ob + self.oc)[1]

    def sound(self, z):
        """the comoving sound horizon at z, with the baryons' load of 3 rho_b/4 rho_gamma on the photons."""
        load = lambda lz: 3/4*self.ob/FIT_GAMMA*exp(-lz)
        return quad(lambda lz: exp(lz)/self.E(lz)/sqrt(3*(1 + load(lz))), log(1 + z), log(1e9), limit=300,
                    epsrel=1e-8)[0]

    def distance(self, z, t=FIT_T):
        """the comoving distance, seen at t, to where the radiation was hotter than the fits' unit by 1 + z."""
        return quad(lambda lz: exp(lz)/self.E(lz), log(t/FIT_T), log(1 + z), limit=300, epsrel=1e-8)[0]

    def look(self, t):
        """what is seen at t: the acoustic angle theta_MC, by the formula that defines it, H0/100, the shares of
        matter and of the vacuum, the sound horizon at the drag, the age in units of 1/(100 km/s/Mpc), and the
        deceleration."""
        lt = log(t/FIT_T)
        h = self.E(lt)
        z = borrowed.last_scattering(self.ob, self.ob + self.oc + self.radiation(0.0))[0]
        wave = lambda lz: exp(lz)/self.E(lz)/sqrt(3*(1 + borrowed.THETA_LOAD*self.ob*exp(-lz)))
        horizon = quad(wave, log(1 + z), log(1e8), limit=400, epsrel=1e-9)[0]
        cold, neutrinos = (self.ob + self.oc)*exp(3*lt), self.radiation(lt)*exp(4*lt)
        return dict(theta=horizon/self.distance(z, t), h=h, matter=(cold + neutrinos)/h**2, vacuum=self.oL/h**2,
                    ruler=self.sound(self.z_drag)*ruler(),
                    age=quad(lambda lz: 1/self.E(lz), lt, log(1e8), limit=300)[0],
                    q0=0.5*(cold - 2*self.oL + 2*FIT_GAMMA*exp(4*lt) + neutrinos)/h**2)


def ruler():
    """the sound horizon at the drag in one published solution, over that of our fits at the same densities, as a
    correction of the fits."""
    at = borrowed.CMB_POINT
    s = Sky.of(at['ob'], at['oc'], [0, 0, at['nu']], at['h'], N_eff=at['N_eff'])
    return given.cmb_ruler/s.sound(s.z_drag)


def transfer(k, ob, oc, h, t):
    """the transfer function of eisenstein1998 without oscillations; k in the unit of that fit, 1/Mpc."""
    om = ob + oc
    s = 44.5*log(9.83/om)/sqrt(1 + 10*ob**0.75)
    al = 1 - 0.328*log(431*om)*ob/om + 0.38*log(22.3*om)*(ob/om)**2
    shape = om/h*(al + (1 - al)/(1 + (0.43*k*s)**4))
    q = k/h*(t/borrowed.TRANSFER_T)**2/shape
    L = log(2*e + 1.8*q)
    return L/(L + (14.2 + 731/(1 + 62.5*q))*q*q)


def clustering(ob, oc, h, ns, t):
    """sigma_8 up to a constant: the transfer function, and the growth to today."""
    Om = (ob + oc)/h**2
    ball = lambda x: 3*(sin(x) - x*cos(x))/x**3

    def power(lnk):
        k = exp(lnk)
        return k**4*(k/0.05)**(ns - 1)*transfer(k, ob, oc, h, t)**2*ball(8*k/h)**2
    E = lambda a: sqrt(Om/a**3 + 1 - Om)
    growth = quad(lambda a: (a*E(a))**-3, 1e-5, 1)[0]
    return sqrt(quad(power, log(1e-4), log(20.0), limit=300)[0])*growth/h**2


def forest_shape(ob, oc, h, A, ns, running, t):
    """(power up to a constant, slope) of matter at z = 3 and 0.009 s/km, where the Lyman-alpha forest is measured.
    The growth there goes as 1/omega_m."""
    om = ob + oc
    k = 0.009*100*sqrt(om*4**3 + h**2 - om)/4
    tilt = lambda k: (ns - 1 + running/2*log(k/0.05))*log(k/0.05)
    lnP = lambda k: tilt(k) + 2*log(transfer(k, ob, oc, h, t)) + log(k)
    slope = (lnP(k*1.01) - lnP(k/1.01))/(2*log(1.01))
    return A/om**2*exp(lnP(k))*k**3, slope

REDSHIFTS = (.295, .510, .706, .934, 1.321, 1.484, 2.330)  # at which the distances of galaxies are measured


def distances(sky, t):
    """D_V over the sound horizon at the first redshift, and D_M and D_H over it at the others, as seen at t."""
    out, r = {}, sky.look(t)['ruler']
    now = t/FIT_T
    for i, z in enumerate(REDSHIFTS):
        M, H = sky.distance((1 + z)*now - 1, t)/r, now/sky.E(log((1 + z)*now))/r
        if i == 0:
            out['D_V_%.3f' % z] = (z*M*M*H)**(1/3)
        else:
            out['D_M_%.3f' % z], out['D_H_%.3f' % z] = M, H
    return out


def later(sky, t, perturbations, newton):
    """the later universe seen at t, from the densities and from the spectrum of the perturbations: H0 over m_e with
    our G, Omega_m, S8, the power and slope of the Lyman-alpha forest, and the distances."""
    seen, at = sky.look(t), borrowed.S8_AT
    h, A, ns = seen['h'], 1e9*perturbations['A'], perturbations['n']
    H0 = sqrt(8*pi*newton*pi**2/45*FIT_T**4/FIT_GAMMA)*h  # H^2 = 8 pi G rho/3, with pi^2 T^4/15 for photons
    there = at['ob'], at['oc'], at['h']
    clumps = clustering(sky.ob, sky.oc, h, ns, t)/clustering(*there, at['ns'], t)
    S8 = given.sigma8*sqrt(A/at['A'])*clumps*sqrt(seen['matter']/.3)
    power, slope = forest_shape(sky.ob, sky.oc, h, A, ns, perturbations['running'], t)
    power_there, slope_there = forest_shape(**borrowed.FOREST_AT, t=t)
    return dict(H0=H0, Omega_m=seen['matter'], S8=S8, forest_power=given.forest_power*power/power_there,
                forest_slope=given.forest_slope + slope - slope_there, **distances(sky, t))


# --- the light elements
def light_elements(eta, tau_n):
    """D/H in 1e-5, 7Li/H in 1e-10, and the share of helium by mass, each as (value, error of the rates), by published
    networks of nuclear reactions, carried to our eta and to our lifetime of the neutron in seconds."""
    def carried(name, powers):
        place = borrowed.ELEMENT_PLACES[name]
        factor = (eta*1e10/place[0])**powers[0]*(tau_n/place[1])**powers[1]
        return getattr(given, name)*factor, borrowed.TABLE[name].error*factor
    out = {element: borrowed.mean_of(carried(element + '_yeh', powers), carried(element + '_pitrou', powers))
           for element, powers in borrowed.ELEMENT_SLOPES.items()}
    return dict(out, helium=carried('helium', borrowed.HELIUM_POWERS))
