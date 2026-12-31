"""gravity: the bit scale, Newton's constant, and the cosmological constant (the paper's Secs. Gravity and Dark
energy)."""
from math import exp, log, pi, sqrt

from .counts import ALPHA, LEPTON, OTHER_PAIRS
from .register import held, out


def newton(Ma):
    """G m_e^2 = a/(4 ln 2), with a = 1/M_a^2 the area of one bit (eq:G)."""
    return 1/(4*log(2)*Ma**2)


def handed_over(Ma):
    """the bit scale as all others take it, by the value of G."""
    G = out('G', newton(Ma))
    return 1/sqrt(4*log(2)*G) if held('G') else Ma


MEASUREMENTS_FREE = (1 - ALPHA**3)**2  # the chance that both measurements of a turn are free
# M_a/m_e, from alpha(0) [35 + 2 ln(M_a/m_e)] = this chance (eq:lightG)
BIT_SCALE = handed_over(exp((MEASUREMENTS_FREE/ALPHA - OTHER_PAIRS)/2))
PLANCK_OVER_BIT = sqrt(4*log(2)/(8*pi))  # the reduced Planck mass over M_a
# log2 of N_t = (67 e^(1/alpha))^2, the bits of the final horizon (eq:Nt)
LOG2_HORIZON = (2*log(LEPTON[0]) + 2/ALPHA)/log(2)
G_LAMBDA = out('Lambda', 3*pi/(LEPTON[0]**2*exp(2/ALPHA)*log(2)))  # G Lambda (eq:Nt)
