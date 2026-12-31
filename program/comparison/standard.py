"""standard: the standard theories on the same rows, with their constants fitted, beside our totals.

The later universe is computed: flat LambdaCDM, with its five constants fitted at once to the microwave background and
to the 19 rows, and with distances, clustering, and the Lyman-alpha forest by the same code as ours. For the
electroweak rows, the differences are those of the Standard Model's own global fit, as published. On all other rows,
the standard theories give what ours does, or need the same calculation of lattice QCD, and we take their chi-squared
as equal to ours. This is an estimate and no fit.
"""
import numpy as np
from scipy.optimize import brentq, least_squares

from theory import cosmology
from theory.borrowed import CMB_POINT
from theory.gravity import newton
from . import measured
from .measured import BIT_SCALE_BY_G, GEV, HBAR, LATEST, MPC, SIGNIFICANCE, STANDARD_FIT, T_NOW


SKY = ('omega_b', 'omega_c', 'theta_MC', 'A_s', 'n_s')
LATER = (('H_0', 'Omega_m', 'S_8', 'forest_power', 'forest_slope')
         + tuple(k for k in LATEST if k[:4] in ('D_V_', 'D_M_', 'D_H_')))


def covariance(keys):
    """the measurements' uncertainties and published correlations."""
    e = np.array([LATEST[k].up for k in keys])
    C = np.diag(e**2)
    for a, b, r in measured.CORRELATIONS:
        if a in keys and b in keys:
            i, j = keys.index(a), keys.index(b)
            C[i, j] = C[j, i] = r*e[i]*e[j]
    return C


def universe(omega_b, omega_c, theta, amplitude, tilt):
    """the later universe of flat LambdaCDM with one neutrino of 0.06 eV, for its five constants."""

    def sky(h):
        return cosmology.Sky.of(omega_b, omega_c, [0, 0, CMB_POINT['nu']], h)
    h = brentq(lambda h: 100*sky(h).look(T_NOW)['theta'] - theta, .55, .85, xtol=1e-7)
    late = cosmology.later(sky(h), T_NOW, dict(A=1e-9*amplitude, n=tilt, running=0.0), newton(BIT_SCALE_BY_G))
    late.update(H_0=late.pop('H0')*GEV/HBAR*MPC/1e5, S_8=late.pop('S8'))
    return np.array([late[k] for k in LATER])


def fit():
    """chi-squared of the fitted LambdaCDM on the 19 rows of the later universe and on the five of the microwave
    background."""
    center, spread = (np.array([getattr(LATEST[k], name) for k in SKY]) for name in ('value', 'up'))
    m = np.array([LATEST[k].value for k in LATER])
    W5, W = (np.linalg.inv(covariance(keys)) for keys in (SKY, LATER))
    root5, root = np.linalg.cholesky(W5).T, np.linalg.cholesky(W).T

    def misses(y):
        return np.concatenate([root5@(y*spread), root@(universe(*(center + y*spread)) - m)])
    best = least_squares(misses, np.zeros(5), diff_step=1e-2).x*spread
    d = universe(*(center + best)) - m
    streaming = SIGNIFICANCE['streaming'][0]**2  # the same significance for any such universe
    return dict(later=float(d@W@d) + streaming, sky=float(best@W5@best),
                constants=dict(zip(SKY, center + best)))


def electroweak():
    """the sum of the squared differences of the Standard Model's own fit on the 18 electroweak rows that are
    tested."""
    return sum(x*x for x in STANDARD_FIT.values())
