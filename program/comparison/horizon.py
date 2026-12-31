"""horizon: the final horizon of the universe in today's units (the paper's Sec. Future; tab:future)."""
from math import exp, log, pi, sqrt

from scipy.integrate import quad
from scipy.optimize import brentq

from theory.borrowed import FIT_T
from .measured import MPC, NEWTON, T_NOW

YEAR, LIGHT_YEAR = 3.15576e7, 9.4607304725808e15  # in s and m
BOLTZMANN, C, HBAR, SUN = 1.380649e-23, 299792458.0, 1.054571817e-34, 1.98841e30  # in SI units
TODAY = 2.7255  # K (fixsen2009)


def figures(sky):
    """{macro of the paper: value} for our universe, which ends with the energy of the vacuum alone."""
    hundred = 1e7/MPC  # 100 km/s/Mpc in 1/s
    rate = sqrt(sky.oL)*hundred  # of the final expansion
    temperature = HBAR*rate/(2*pi*BOLTZMANN)  # its horizon's temperature in K
    now = log(T_NOW/FIT_T)

    def way(begin, end):
        """the comoving distance of light between two scale factors, in today's lengths and c/(100 km/s/Mpc)."""
        return quad(lambda x: exp(x - now)/sky.E(x), begin, end, limit=300)[0]
    ahead = way(now - 60, now)  # the event horizon: the farthest place that light sent today will reach
    behind = brentq(lambda x: way(now, x) - ahead, now + 0.1, now + 3)  # a source at this distance, as seen today
    return dict(FutTdS=temperature*1e30, FutEH=ahead/hundred*C/LIGHT_YEAR/1e9, FutZEH=exp(behind - now) - 1,
                FutBBkg=C*C/(BOLTZMANN*temperature)/1e69, FutCMBdS=log(TODAY/temperature)/rate/YEAR/1e12,
                FutHoleMax=HBAR*C**3/(8*pi*NEWTON*1e-11*BOLTZMANN*temperature)/SUN/1e22)
