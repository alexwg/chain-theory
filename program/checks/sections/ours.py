"""ours: the program's values and functions, under the short names that the scripts of this folder use.

chain    the theory: chain.NAME is a function or a value of one of its modules. A script may set some of them to
         compute an alternative, and then every module that uses the value takes it.
C        the measurements and chi-squared, with the names of KEYS
CLOSED   the values that need the counts alone; OWN, those of our solution; DENSITY, the two densities of matter
World    all of these together, with the sky
our      our value of a row, by its name in python3 chain_theory.py --list
"""
import math
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT))
from comparison import compare, measured
from comparison.values import CONSTANTS, FOLLOW, LISTS, ROWS, Ours
from theory import (asymmetry, borrowed, cosmology, counts, decays, gravity, masses, mixing, neutrinos, running,
                    solution)


class Point(solution.Solution):
    """a solution of the theory, with a few shorter names."""

    def __init__(self, Ma=None, shift=None, mb=None, top=None, near=None, scale=None):
        solution.UNIT = (counts.QUARK[1]/counts.LEPTON[0])**2  # a script may have changed the counts
        super().__init__(scale or 'light', Ma, shift, mb, top, near)
        nu = self.nu
        self.lam_nu, self.kappa, self.r_run, self.r_match = nu['scale'], nu['kappa'], nu['running'], nu['matching']
        self.alpha_G, self.b_at_mH, self.ph, self.d_ = self.newton, self.b_at_higgs, self.photon, self.d
        self.GW, self.BRW = decays.w_boson(self)
        self.unit, self.conv = solution.UNIT, self.at_proton

    @property
    def V_H(self):
        """the MS-bar vev at m_H: the counted vev without the electron's weak cloud."""
        y = running.run_sm(self.y, self.Mt/self.G, self.Mh/self.G)
        g2, gY = y[1], 0.6*y[0]
        gz, k = g2 + gY, running.K1
        left, right, V = -0.5 + gY/gz, gY/gz, counts.V_COUNT/self.G
        for _ in range(4):
            cloud = g2/2*0.75*k + gz*k*((left**2 + right**2)*0.75 + left*right*(
                1 - 3*math.log(gz*V*V/4/(self.Mh/self.G)**2)))
            V = counts.V_COUNT/self.G/(1 + cloud + borrowed.given.cloud_two)
        return V*self.G

    scheme_shift = 0.0  # 1/alpha_s less 1/(2 alpha) at the bit scale, for schemes other than MS-bar

    def miss(self, x):
        f, y = super().miss(x)
        return f - np.array([0, 0, self.scheme_shift/50]), y

    def started(self, inv6, s2, g3, yt, quartic, Mt, MZ, mb):
        """the couplings at the top's pole from measured ones: 1/alpha and the weak angle in six flavors at M_Z, g_3
        and the two others at the pole. Masses in GeV."""
        fit = running.V_FIT
        want = np.array([4*math.pi/(inv6*(1 - s2))*5/3, 4*math.pi/(inv6*s2)])
        g, small = want.copy(), (2*(mb/fit)**2, 2*(self.m_tau*measured.GEV/fit)**2)
        for _ in range(8):
            y = np.array([g[0], g[1], g3**2, yt**2, *small, quartic])
            z = running.run_sm(y, Mt, MZ)[:2]
            g = g*want/z
            if max(abs(z/want - 1)) < 1e-11:
                break
        return np.array([g[0], g[1], g3**2, yt**2, *small, quartic])


class Sky(cosmology.Sky):
    """the sky for a bit scale and three masses of neutrinos; f_BL: another share of B - L that is left."""
    share = None

    def __init__(self, Ma, neutrinos, f_BL=None):
        if Sky.share is None:
            Sky.share = ours().sky.left
        left = f_BL or Sky.share
        rho = np.pi**2/15*borrowed.FIT_T**4/borrowed.FIT_GAMMA
        self.left, (self.eta, relics) = left, cosmology.matter(left)
        baryon = counts.HYDROGEN*counts.PROTON
        self.ob = self.eta*2*borrowed.Z3/np.pi**2*borrowed.FIT_T**3*baryon/rho
        self.ratio = relics*Ma/baryon
        self.oc = self.ob*self.ratio
        self.oL = cosmology.G_LAMBDA*4*math.log(2)*Ma**2*(gravity.PLANCK_OVER_BIT*Ma)**2/rho
        self.neutrinos, self.N_eff = list(neutrinos), borrowed.given.N_eff
        self.settle()

    nu = property(lambda self: self.neutrinos, lambda self, x: setattr(self, 'neutrinos', x))
    b = property(lambda self: self.ob)
    n = property(lambda self: self.radiation)
    scale = property(lambda self: (1.0, cosmology.ruler()))

    def setup(self):
        """to be called after a change of a density or a mass."""
        if 'N_eff' not in self.__dict__:
            self.N_eff = borrowed.given.N_eff
        self.settle()

    def look(self, t):
        seen = super().look(t)
        return dict(seen, Om=seen['matter'], OL=seen['vacuum'], rd=seen['ruler'])



class Perturbations(cosmology.Perturbations):
    """the perturbations of inflation, with shorter names."""
    jend = property(lambda self: self.units, lambda self, x: setattr(self, 'units', x))
    s = property(lambda self: self.path, lambda self, x: setattr(self, 'path', x))
    N1 = property(lambda self: self.N_end, lambda self, x: setattr(self, 'N_end', x))

    def background(self, H0):
        self.H0 = H0
        return super().background(H0)


def matrices(first=0.0, label=1.5, carried=None, top_string=8/9, hop=(math.pi/2, math.pi/6), share=None):
    """the quarks' mass matrices of theory/mixing.py without the weight g of a step, with factors that can be changed
    (tab:factors): label, f of the first step; carried, the three c; top_string, f of the step to the top; hop, the
    two phases of the up members; share, rho."""
    plane = counts.plane_chance(2, 3)
    s = np.array(counts.QUARK)/counts.QUARK[1]
    c = np.array([1/plane**2, 1/plane**2, 1/plane**3]) if carried is None else np.array(carried)
    kept = counts.KEPT/counts.KEPT_OF if share is None else share
    exchange = 1/math.sqrt(counts.color_ways(2))
    d, u = [counts.color_ways(k) for k in (2, 1, 0)], [counts.color_ways(k) for k in (0, 1, 0)]
    Mu, Md = np.zeros((3, 3), complex), np.zeros((3, 3), complex)
    for i, (down, up) in enumerate(zip((first, 1, 3), (1, 1, 3))):
        Md[i, i], Mu[i, i] = down*s[i]**2, kept*up*(c[i]*s[i])**2
    for i, (fd, fu) in enumerate(((label, label), (1.0, top_string))):
        Md[i, i+1] = Md[i+1, i] = s[i]*s[i+1]*math.sqrt(d[i]*d[i+1])*exchange*fd
        Mu[i, i+1] = kept*c[i]*c[i+1]*s[i]*s[i+1]*math.sqrt(u[i]*u[i+1])*exchange*fu*np.exp(1j*hop[i])
        Mu[i+1, i] = np.conj(Mu[i, i+1])
    return Mu, Md


def with_steps(pair):
    """mass matrices with the weight g of a step on the entries off their diagonals."""
    diagonals = [np.diag(np.diag(M)) for M in pair]
    return tuple(D + (np.array(M, complex) - D)*mixing.STEP_WEIGHT for M, D in zip(pair, diagonals))


def quark_ratios(top_scale=1.0, **factors):
    """as in theory/mixing.py, for the matrices with these factors."""
    old = mixing.texture
    if factors:
        mixing.texture = lambda first=0.0: with_steps(matrices(first, **factors))
    try:
        return _RATIOS(top_scale)
    finally:
        mixing.texture = old


_ours = None


def ours():
    """our solution with all of its values, computed once."""
    global _ours
    if _ours is None:
        _ours = Ours()
    return _ours


class Given:
    """the borrowed numbers, and our own share of B - L."""

    def __getattr__(self, name):
        return ours().sky.left if name == 'f_BL' else getattr(borrowed.given, name)


def end():
    e = cosmology.inflation_end()
    return dict(mX=e['mass'], dS=e['entropy'], H=e['H'], T=e['T'], n=counts.PLACES)


# the module and the name of a value, where a script uses another name
HOME = {'ALPHA_EFF_MU': (masses, 'ALPHA_AT_MUON'), 'DRESS': (running, 'RESPONSE'),
        'DRESS_CLOUD': (running, 'OPENED_CLOUD'), 'LOG2_NT': (gravity, 'LOG2_HORIZON'),
        'MP_OVER_MA': (gravity, 'PLANCK_OVER_BIT'),
        'SUM_K': (counts, 'SUM_WAYS'), 'SUM_ROOT': (counts, 'SUM_ROOTS'), 'REC': (counts, 'RECORDS'),
        'N_REGISTER': (counts, 'REGISTER')}
MODULES = (counts, running, masses, mixing, neutrinos, gravity, cosmology, decays, borrowed, solution, asymmetry)


class Chain:
    """the names of the theory's modules in one place."""

    def __getattr__(self, name):
        if name == '_texture':
            return _texture[0]
        if name == 'texture':
            return lambda first=0.0, **k: with_steps(_texture[0](first, **k))
        if name in HOME:
            module, name = HOME[name]
            return getattr(module, name)
        for module in MODULES:
            if hasattr(module, name):
                return getattr(module, name)
        if name == 'pub':
            return borrowed
        raise AttributeError(name)

    def __setattr__(self, name, value):
        if name == '_texture':  # the matrices of a script, or again our own
            mixing.texture = _TEXTURE if value is matrices else lambda first=0.0: with_steps(value(first))
            _texture[0] = value
            return
        name = HOME[name][1] if name in HOME else name
        found = [module for module in MODULES if hasattr(module, name)]
        if not found:
            raise AttributeError(name)
        for module in found:
            setattr(module, name, value)

chain = Chain()
Chain.Point, Chain.Sky, Chain.P, Chain.END = Point, Sky, Given(), end()
Chain.Perturbations, Chain.quark_ratios = Perturbations, staticmethod(quark_ratios)
Chain.ring_closed = staticmethod(lambda: neutrinos.RING)
_TEXTURE, _RATIOS, _texture = mixing.texture, mixing.quark_ratios, [matrices]
Chain.LIGHT_MA = {'light3': gravity.BIT_SCALE}


def muon_width(s):
    """the muon's width by our G_F, with two loops of photons."""
    G, a = 1/(math.sqrt(2)*s.v**2), masses.ALPHA_AT_MUON/math.pi
    return (G**2*masses.MUON**5/(192*math.pi**3)*decays.phase_space(1/masses.MUON**2)*(1 + 3/5*(masses.MUON/s.MW)**2)
            *(1 + a/2*(25/4 - math.pi**2) + 6.64*a**2))


def results():
    """{group: {name: value}} of our solution."""
    o = ours()
    s, e = o.s, Chain.END
    para, ortho = decays.positronium_rates()
    r = {'closed': dict(G_Lambda=gravity.G_LAMBDA, H_end=e['H'], T_end=e['T'], relic=e['mX'], relic_entropy=e['dS'],
                        alpha_inverse=1/counts.ALPHA, alpha_eff_muon=1/masses.ALPHA_AT_MUON, eta=o.sky.eta,
                        log2_Nt=gravity.LOG2_HORIZON, muon=masses.MUON, proton=counts.PROTON, tau=s.m_tau, para=para,
                        ortho=ortho, n_BL=counts.PLACES*o.sky.left)}
    width, share = decays.w_boson(s)
    lifetime = decays.tau_width(s)
    r['own_scale'] = dict(
        {k: getattr(s, k) for k in ('Ma', 'alpha_s', 's2', 'Mh', 'Mt', 'mt', 'MZ', 'MW', 'v', 'mb', 'mc', 'dhad',
                                    'dlep', 'inv5', 'lam3_mN', 'top_scale')},
        m_tau=s.m_tau, R_tau=decays.tau_hadrons(s), G_mu=muon_width(s), alpha_G=s.newton, GW=width, BRW=share,
        G_tau=lifetime, lam_nu=s.nu['scale'], kappa=s.nu['kappa'],
        inv_alpha_Ma=float(s.at_Ma[0]), s2_Ma=float(s.at_Ma[2]), Z=s.Z, nu=s.nu, V=abs(s.V))
    r['sixty_seven'] = dict(ob=o.sky.ob, oc=o.sky.oc)
    r['quoted_at'] = dict(k_over_T=measured.PIVOT, t=measured.T_NOW)
    return r


def our(name):
    """our value of a row, by its name in python3 chain_theory.py --list."""
    return ours().values[name]


DESI = measured.DESI
R = results()
CLOSED, OWN, DENSITY = R['closed'], R['own_scale'], R['sixty_seven']
# in units of m_e = c = hbar = k = 1, and what they are in others
ALPHA, MUON, PROTON = counts.ALPHA, masses.MUON, counts.PROTON
AL, AINV = ALPHA, 1/ALPHA
MP, MMU, MTAU = PROTON, MUON, OWN['m_tau']
MEEV = 510998.95069  # m_e c^2 in eV
GEV = MEEV*1e-9
V = OWN['v']*GEV
HBAR, HJ = 6.582119569e-16, 1.054571817e-34  # eV s, J s
HBARC = 197.3269804  # MeV fm
KB, EV = 8.617333262e-5, 1.602176634e-19  # eV/K, J
CL, GN = 299792458.0, 6.67430e-11  # m/s, m^3/kg/s^2
LP = math.sqrt(HJ*GN/CL**3)  # Planck's length in m
TP = LP/CL
MPLANCK = math.sqrt(HJ*CL/GN)*CL**2/EV/1e9  # GeV
YEAR = 365.25*86400  # s
LNT = math.log(2)


# --- the data, by short names
KEYS = dict(
    ainv='alpha', mu='m_mu', tau='m_tau', mp='m_p', als='alpha_s', v='v', MH='m_H', MZ='M_Z', Mt='m_t',
    dhad='dalpha_had', s_ud='m_s/m_ud', ud='m_u/m_d', cs='m_c/m_s', bs='m_b/m_s', tb='m_t/m_b', ms='m_s', Vus='V_us',
    Vcb='V_cb', Vub='V_ub', Vud='V_ud', Vcd='V_cd', Vcs='V_cs', Vtb='V_tb', phi1='sin2phi_1', phi2='phi_2',
    phi3='phi_3', MW='M_W', GW='W_width', BW='W_to_lnu', se_h='angle_colliders', se_Q='angle_QFB', Al_L='A_l_LEP',
    Al_S='A_l_SLD', GZ='Z_width', had='Z_hadrons', Rl='R_l', FBl='AFB_l', Rb='R_b', Rc='R_c', FBb='AFB_b',
    FBc='AFB_c', Ab='A_b', Ac='A_c', As='A_strange', D21='dm21', D31='dm31', s12='s12', s13='s13', s23='s23',
    delta='delta', G='G',
    ob='omega_b', oc='omega_c', theta='theta_MC', As_='A_s', ns='n_s', thbar='theta_bar', phis='phi_s', dmd='dm_d',
    dms='dm_s', bsmm='Bs_mumu', epsK='eps_K', Gt='t_width',
    GH='H_width', pPs='paraPs', oPs='orthoPs', tau_r='tau_mu/e', tau_t='tau_lifetime')

SHORT = {key: short for short, key in KEYS.items()}
SIXTY = [key for key, _, group in ROWS if group in LISTS[CONSTANTS] + LISTS[FOLLOW]]


def data(table):
    """{short name: ('', '', value, up, down)}; G over the measured one."""
    out = {}
    for short, key in KEYS.items():
        entry = table.get(key, measured.LATEST.get(key))
        if entry:
            scale = measured.NEWTON if short == 'G' else 1.0
            sides = [x/scale if short == 'G' else x for x in (entry.up, entry.down)]
            out[short] = ('', '', entry.value/scale, *sides)
    return out


class Compare:
    """the units and the measurements, with the names that the scripts use."""
    GEV, MEV, EV, HBAR, HBARC, MPC, T_NOW, PIVOT = (getattr(measured, k) for k in (
        'GEV', 'MEV', 'EV', 'HBAR', 'HBARC', 'MPC', 'T_NOW', 'PIVOT'))
    G_NEWTON, PLANCK_MASS = measured.NEWTON, measured.PLANCK_MASS
    DATA = data(measured.LATEST)  # what the paper compares with
    PUBLISHED = data(measured.AVERAGE)  # the published averages in the place of the latest data
    # omega_b, omega_c, 100 theta_MC, 1e9 A_s, and n_s by other fits (planck2018; omori2026)
    SCENARIOS = {'Planck 2018 alone': dict(ob=(0.02241, 0.00015, 0.00015), oc=(0.1200, 0.0012, 0.0012), theta=(
        1.04083, 0.00031, 0.00031), As_=(2.100, 0.030, 0.030), ns=(0.9649, 0.0042, 0.0042)),
                 "microwave fit without SPT's lensing": dict(ob=(0.022461, 0.000096, 0.000096), ns=(
                     0.9694, 0.0035, 0.0035), As_=(2.1244, 0.0234, 0.0234), oc=(0.1200, 0.0011, 0.0011))}
    COUNTED = [k for k, key in KEYS.items() if key in SIXTY]
    LATEST = {k: x[2:] for k, x in data(measured.LATEST).items()}
    CORR = [(SHORT.get(a), SHORT.get(b), r) for a, b, r in measured.CORRELATIONS]
    LATEST_CORR = [(SHORT[a], SHORT[b], r) for a, b, r in measured.LATEST_CORRELATIONS]

    @staticmethod
    def perturbations():
        r = ours().perturbations
        return dict(r, run=r['running'], Hstar=r['H']*Chain.END['H']/gravity.PLANCK_OVER_BIT)

    @staticmethod
    def center_of(s):
        """our values at a solution, by the short names."""
        o = ours()
        x = o.all_of(s) if s is not o.s else o.values
        out = {k: x[key]/(measured.NEWTON if k == 'G' else 1) for k, key in KEYS.items() if key in x}
        return dict(out, _nu=[float(m) for m in s.nu['m']])

    @staticmethod
    def uncertainty():
        """our own uncertainty of each value."""
        own = ours().uncertainty()
        return {k: own[key]/(measured.NEWTON if k == 'G' else 1) for k, key in KEYS.items() if key in own}

    @staticmethod
    def sigma(entry, x):
        """the measurement's uncertainty on the side of our value x."""
        return compare.error_beside(measured.Measured(*entry[2:5], 'no', '', ''), x)

    @staticmethod
    def quad_nu(center):
        """(chi-squared of the neutrinos' six values together,)."""
        return compare.neutrino_table({KEYS[k]: center[k] for k in KEYS_NU}),

    @staticmethod
    def chi2_of(center, change=None, corr=(), drop=()):
        """chi-squared of these values by the measurements' uncertainties and published correlations. change: data in
        the place of the averages; corr: correlations that they bring; drop: the names that are left out."""
        table = {k: x[2:] for k, x in Compare.PUBLISHED.items() if k not in drop}
        table.update({k: x for k, x in (change or {}).items() if k in table})
        entries = {k: measured.Measured(*x, 'no', '', '') for k, x in table.items()}
        pull = {k: (center[k] - x.value)/compare.error_beside(x, center[k], KEYS[k]) for k, x in entries.items()}
        whole = all(k in pull for k in KEYS_NU)
        names = [k for k in pull if not (whole and k in KEYS_NU)]
        C = np.eye(len(names))
        for a, b, r in Compare.CORR + list(corr or ()):
            if a in names and b in names:
                i, j = names.index(a), names.index(b)
                C[i, j] = C[j, i] = r
        d = np.array([pull[k] for k in names])
        table_part = compare.neutrino_table({KEYS[k]: center[k] for k in KEYS_NU}) if whole else 0.0
        return dict(chi2=float(d@np.linalg.solve(C, d)) + table_part, n=len(pull), pulls=pull)

KEYS_NU = {k: KEYS[k] for k in ('s12', 'D21', 's13', 'D31', 's23', 'delta')}


class World:
    """our solution, its sky, and the units together."""

    def __init__(self):
        o = ours()
        self.chain, self.C, self.P, self.p, self.END = chain, Compare, Chain.P, Point(near=o.s), Chain.END
        self.own, self.T = Compare.center_of(o.s), measured.T_NOW
        self.sky = Sky(self.p.Ma, self.p.nu['m'])
        self.GEV, self.MPC, self.HBAR, self.HBARC = measured.GEV, measured.MPC, measured.HBAR, measured.HBARC
        self.look, self.Ma = self.sky.look(self.T), self.p.Ma*measured.GEV


def late(s, t, A, n):
    """the later universe of a solution, seen at t: Omega_m and S_8."""
    sky = Sky(s.Ma, s.nu['m'])
    seen, at = sky.look(t), borrowed.S8_AT
    grown = cosmology.clustering(sky.ob, sky.oc, seen['h'], n, t)/cosmology.clustering(
        at['ob'], at['oc'], at['h'], at['ns'], t)
    S8 = borrowed.given.sigma8*math.sqrt(1e9*A/at['A'])*grown*math.sqrt(seen['Om']/0.3)
    return dict(Omega_m=seen['Om'], S8=S8)


C = Compare


def by_color():
    """our values where color, by the scale of lattice QCD, sets the bit scale in the place of light."""
    o = Ours(scale='lattice')
    out = {k: o.values[key]/(measured.NEWTON if k == 'G' else 1) for k, key in KEYS.items() if key in o.values}
    return dict(out, lam3_mN=o.s.lam3_mN, s2=o.s.s2, Ma=o.s.Ma*measured.GEV, inva=float(o.s.at_Ma[0]),
                s2Ma=float(o.s.at_Ma[2]))


# --- for the couplings, the top, and the quarks
GIVEN, pub, MA, MEV = Chain.P, borrowed, gravity.BIT_SCALE*GEV, MEEV*1e-6


def hadrons():
    """{name: ours and the measured} of the hadrons and their decays."""
    return {key: dict(ours=ours().values[key], measured=measured.LATEST[key].value) for key, _, group in ROWS
            if group in ('hadrons', 'decays')}


def base():
    """our solution."""
    global _base
    if _base is None:
        _base = Point(near=ours().s)
    return _base

_base = None


def yukawa_and_quartic(Mt, Mh, alpha_s):
    """the top's Yukawa coupling and the self-coupling of the Higgs boson at the top's pole."""
    return borrowed.top_yukawa(Mt, Mh, alpha_s), borrowed.higgs_quartic(Mt, Mh)

Chain.yukawa_and_quartic = staticmethod(yukawa_and_quartic)
