"""uncertainties: the causes of our own uncertainties. Each borrowed number, and the end of each series, is moved by
its error, and the theory is solved again. So one cause moves all the values that depend on it together.
"""
from contextlib import contextmanager

from . import borrowed
from .borrowed import TABLE

# name: (size, what it is). Solution(shift={name: size}) moves it.
SHIFTS = dict(lattice=(0.0222,
                       'Lambda3 in the flow scale by lattice QCD, with its running (for scale=\'lattice\' alone)'),
                       nucleon=(0.0081, 'the nucleon\'s mass in the flow scale'),
                       quark=(0.0007, 'the series of the quarks\' masses from m_p'),
                       top=(0.0004, 'the pole of the top from its running mass'),
                       hadrons=(4.8e-5, 'the hadrons\' share of the running of alpha'),
                       angle=(4.7e-5, 'the effective weak angle at two loops'),
                       poles=(2.0e-3, 'M_Z and M_W from the couplings: three loops beyond QCD'),
                       inv_alpha=(0.001, 'the matching of alpha at three loops'),
                       dress=(0.05, 'the next order of the weak dressing, relative'),
                       nu=(0.0003, 'the running of the neutrinos\' operator'),
                       kappa=(0.0002, 'kappa, one loop at the bit scale'),
                       v=(8.8e-6, 'the relation of the vev to G_F'),
                       bag=(TABLE['fBsB_fpi'].error/TABLE['fBsB_fpi'].value,
                            'f_Bs sqrt(B) of lattice QCD, which Delta m_s and Delta m_d share'),
                       unit=(0.008, 'the pion\'s decay constant in the flow scale'))
# for the B - L that is left: the rates of the plasma's reactions, relative, and the e-folds that may pass before the
# plasma is in equilibrium
BEGINNING = dict(scattering_next=0.03, winding_weak=0.08, winding_strong=0.10, handedness_rates=0.12, capacities=0.1,
                 c_sph=0.0015)
LATE_START = 0.3
PLASMA = 0.0003  # of the densities of matter, relative: the plasma's states at the end of inflation and today
HEAT_TIME = 0.0003  # of the densities of matter, relative: the time in which inflation's motion turns to heat
FIRST_WAVE = 0.0004  # of omega_c, relative: the relics' states of negative energy, by the wave with which a relic begins
DRAG_FIT = 1.5e-5  # of 100 theta_MC: the fit of last scattering
KNOWN_SHARE = 0.002  # of A_s, relative: the error of the 0.4(2)% that is never known
QUARKS_AT = dict(pion=0.012, kaon=0.011)  # of the light quarks at which lattices quote their results, relative


@contextmanager
def turned(name, change):
    """one borrowed number, changed by a relative amount as long as the block lasts."""
    borrowed.FACTOR[name] = 1 + change
    try:
        yield
    finally:
        borrowed.FACTOR[name] = 1.0


@contextmanager
def points_moved(meson, change):
    """the pion or the kaon at which the lattices quote their results, moved by a relative amount of its square."""
    old = dict(borrowed.POINTS)
    pion, kaon = (1 + change/2 if meson == m else 1 for m in ('pion', 'kaon'))
    borrowed.POINTS.update({k: (a*pion, b*kaon) for k, (a, b) in old.items()})
    try:
        yield
    finally:
        borrowed.POINTS.update(old)


def hadron_moves():
    """(name, context) for every borrowed number of the hadrons, and for the light quarks at which it is quoted."""
    for name in borrowed.HADRONS:
        entry = TABLE[name]
        if entry.error:
            yield name, turned(name, entry.error/entry.value)
    for name in ('pion_line', 'kaon_line'):
        yield name, turned(name, SHIFTS['unit'][0])
    for meson, change in QUARKS_AT.items():
        yield 'the ' + meson + ' of the lattices', points_moved(meson, change)
