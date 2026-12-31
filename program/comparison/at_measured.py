"""at_measured: our formulas with measured numbers in the place of our own: the neutrinos and the count of the vev at
the measured masses of the top and the Higgs boson. The paper quotes these as tests of single steps (Secs. Neutrinos
and Mass). They enter no comparison.
"""
from math import pi
from types import SimpleNamespace

from scipy.optimize import brentq

from theory import borrowed, neutrinos
from theory.counts import V_COUNT
from theory.running import QCD, inverse_alphas, run_qcd, run_sm, tick_angle
from theory.solution import Solution
from .measured import BIT_SCALE_BY_G, GEV, LATEST

M_C, M_B, M_T_RUNNING = 1.273, 4.186, 162.5  # GeV (pdg2026)
TOP = 172.594  # GeV: the latest direct mass of the top, as in LATEST['m_t']
HIGGS, W, Z = (LATEST[key].value for key in ('m_H', 'M_W', 'M_Z'))  # GeV
FERMI = LATEST['v'].value  # GeV
ALPHA_S = LATEST['alpha_s'].value
G_Y, G_2 = 0.35853877, 0.64765961  # the couplings at the top's pole (martin2019, Eq. (1.11))


def couplings(top, higgs, alpha_s):
    """the couplings at the top's pole for these masses in GeV."""
    q = QCD(M_C, M_B, M_T_RUNNING, Z, alpha_s=alpha_s)
    a6 = run_qcd(q.a6t, M_T_RUNNING, top, 6)[0]
    return [5/3*G_Y**2, G_2**2, 4*pi**2*a6, borrowed.top_yukawa(top, higgs, alpha_s)**2, 0.0155**2, 0.0100**2,
            borrowed.higgs_quartic(top, higgs)]


def neutrinos_there(g):
    """the neutrinos at the measured v, top, and Higgs boson, with the bit scale and the strong coupling of g."""
    y = couplings(TOP, HIGGS, g.alpha_s)
    end = run_sm(y, TOP, g.Ma*GEV)
    inverse = inverse_alphas(end)[0]
    here = SimpleNamespace(G=1/GEV, v=FERMI/GEV, Mt=TOP/GEV, Mh=HIGGS/GEV, MW=W/GEV, alpha_s=g.alpha_s, y=y,
                           Ma=g.Ma, at_Ma=(inverse, None, tick_angle(inverse, end[1]), end),
                           shifted=lambda name: 0.0)
    return neutrinos.solve(here)


def vev_of_the_count(top=TOP, cutoff=HIGGS, higgs=HIGGS):
    """the vev of G_F in GeV that our count gives at these masses, with the count taken at the scale cutoff."""
    here = SimpleNamespace(G=1/GEV, Mh=cutoff/GEV, Mt=top/GEV, shifted=lambda name: 0.0)
    return Solution.pole_of_z(here, couplings(top, higgs, ALPHA_S), V_COUNT)[1]


def asked(of, low, high):
    """the mass at which the count gives the measured vev."""
    return brentq(lambda m: of(m) - FERMI, low, high, xtol=1e-6)


def figures(s, selected):
    """{macro of the paper: value}. s: our own solution; selected: the neutrinos' scale in eV that the measured
    splittings select."""
    casimirs = 1/(2*s.at_Ma[2])  # the energy of the neutrinos' intermediate state over M_a
    g = Solution(Ma=BIT_SCALE_BY_G, near=s)
    n, meV = neutrinos_there(g), 1e9*GEV*1e3
    shift = vev_of_the_count()/FERMI - 1
    closing = asked(lambda m: vev_of_the_count(cutoff=m), 120, 135)
    return dict(NuMeasScale=n['scale']*meV, NuMeasMtwo=n['m'][1]*meV, NuMeasMthree=n['m'][2]*meV,
                NuMeasSum=n['total']*meV, NuMeasMbeta=n['beta']*meV, NuMeasMbb=n['bb']*meV,
                NuMeasPct=100*abs(n['scale']*meV/1e3/selected - 1), NuMX=casimirs*n['scale']*meV/1e3/selected,
                Rnu=n['running']*n['matching'], Rrun=n['running'], NuMajThree=n['m'][2]*meV, Vhat=n['vev']*GEV,
                VCutFactor=1 + shift, VCutHighFull=100*shift, GFCut=-200*shift, MWCut=W*(1 + shift),
                MZCut=Z*(1 + shift), MWCutDiff=W*shift, MZCutDiff=Z*shift,
                VTopAsked=asked(vev_of_the_count, 168, 176), VCutClosing=closing,
                VCutClosingGap=closing - HIGGS)
