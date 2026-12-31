"""coupling_runs: solutions with one change each, for the numbers on the couplings: the weak angle with other
responses of the closed qubit, the bit scale from color at other inputs, and the measured couplings carried up to the
bit scale.
"""
from math import exp, log, pi, sqrt

import numpy as np
from scipy.optimize import brentq

from ours import chain, GEV, GIVEN, LNT, MA, Point


Q = {}
b = chain.Point()
G = b.G
near = b


def other_responses():
    """the weak angle with n closed qubits to a cube, and M_Z with other clouds of an opened qubit"""
    D, K = chain.DRESS, chain.DRESS_CLOUD
    # s-hat^2(M_Z) at our M_Z with n closed qubits to a cube
    def angle(n):
        def f(s2):
            b.miss(np.array([b.Mh/G, s2, b.alpha_s]))
            inv, _, s, e = b.at_Ma
            return s - (0.5 - 4*pi/inv*D*n*(1 - K*e[1]))
        return brentq(f, 0.18, 0.32, xtol=1e-7)
    Q['s2_n'] = {k: angle(eval(k)) for k in ('0', '0.5', '1', '2', '-1')}
    s = Q['s2_n']
    Q['s2_curv'] = (s['2'] - 2*s['1'] + s['0'])/2
    Q['dMZ'] = {}
    for cl in (0, -0.7, -3.3):
        chain.DRESS_CLOUD = cl*2/8/pi**2
        q = chain.Point()
        Q['dMZ'][str(cl)] = (q.MZ - near.MZ)*GEV*1e3
    chain.DRESS_CLOUD = K
    for k, h in (('als_photon_moved', 3*pi/4/LNT/2), ('als_sixth', -3*pi/4/LNT/12)):
        Point.scheme_shift = h
        Q[k] = chain.Point().alpha_s
        Point.scheme_shift = 0.0


def by_color_road():
    """the bit scale from color, at other scales of lattice QCD"""
    lat = lambda x=0.0, near=None: chain.Point(scale='lattice', shift=dict(lattice=x), near=near)
    g = lambda q: (chain.LIGHT_MA['light3']/q.Ma)**2
    l0 = lat()
    l1 = lat(-0.0665, l0)
    l2 = lat(-0.0055, l0)
    Q['lat_G'] = {'0': g(l0)}
    Q['lat_als'] = {'0': l0.alpha_s}
    Q['lat_slope'] = -log(g(l2)/g(l0))/-0.0055
    Q['dals_dx'] = (l0.alpha_s - l2.alpha_s)/0.0055
    Q['dMt_dx'] = (l0.Mt - l2.Mt)*GEV/0.0055
    Q['dMH_dx'] = (l0.Mh - l2.Mh)*GEV/0.0055
    sl = log(g(l1)/g(l0))/(l0.alpha_s - l1.alpha_s)
    Q['lat_G_1170'] = g(l1)*exp(sl*(l1.alpha_s - 0.1170))
    Q['slope_road'] = sl
    Point.scheme_shift = 1/6/pi
    Q['lat_G_dr_bar'] = g(lat(0.0, l0))
    Point.scheme_shift = 0.0


def carried_up():
    """the measured couplings at the bit scale"""
    MZ, Mt, Mh, inv5, s2 = 91.1880, 172.60, 125.20, 127.930, 0.23118
    # the measured couplings at the top's pole
    def run(als):
        q = chain.QCD(1.273/GEV, 4.186/GEV, 162.6/GEV, MZ/GEV, alpha_s=als)
        inv6, s2f = chain.top_threshold(inv5, s2, Mt, MZ, als/pi)
        s2f += GIVEN.angle_two
        g3 = sqrt(4*pi*pi*chain.run_qcd(q.a6t, 162.6, Mt, 6)[0])
        yt, lam = chain.yukawa_and_quartic(Mt, Mh, als)
        return b.started(inv6, s2f, g3, yt, lam, Mt, MZ, 2.75)
    at = lambda y, M: chain.inverse_alphas(chain.run_sm(y, Mt, M))
    r = at(run(0.1185), MA)
    Q['meas_invs'] = r[1]
    r2 = at(run(0.1180), MA)
    Q['slope_als'] = (r2[1] - r2[0]/2 - r[1] + r[0]/2)/0.0005
    f = lambda y, k=0.5: brentq(lambda l: (lambda r: r[1] - r[0]*k)(at(y, exp(l))), log(1e17), log(1e20)
                                if k == 0.5 else log(1e27), xtol=1e-6)
    y = run(0.1185)
    L = f(y)
    Q['slope_lnG'] = 2*(L - f(run(0.1180)))/0.0005
    Q['slope_lnM_inv'] = (r[1] - r[0]/2)/(log(MA) - L)
    Q['three_alpha_lnM'] = abs(brentq(lambda l: (lambda r: r[1] - r[0]/3)(at(y, exp(l))), log(1e8), log(1e18),
                                      xtol=1e-4) - L)
    als = lambda M: brentq(lambda a: (lambda r: r[1] - r[0]/2)(at(run(a), M)), 0.085, 0.165, xtol=1e-5)
    eg = 0.5772156649
    for k, M in (('als_Ma', MA), ('als_MPl', 1.220890e19), ('als_red', 1.220890e19/sqrt(8*pi)),
                 ('als_MS', MA*exp((log(4*pi) - eg)/2)), ('als_-1', MA*exp(-0.5)), ('als_ln4', 2*MA)):
        Q[k] = als(M)
    Q['walk'] = {a: 100*(lambda r: 2*r[1]/r[0] - 1)(at(run(float(a)), MA)) for a in ('0.1171', '0.1189')}


other_responses()
by_color_road()
carried_up()
