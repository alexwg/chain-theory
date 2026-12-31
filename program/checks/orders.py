#!/usr/bin/env python3
"""orders.py: the effect of each known order of the running and of each matching. One order at a time is left out, or
a constant is added, and the theory is solved again. Where a series converges, the next order is smaller than the last
one known.

The columns are our values without the order less those with it, relative for alpha_s, Lambda3/m_N, and Dm^2_31, and
in the units of the values for the others.
"""
import sys
from contextlib import contextmanager
from math import log
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE))
from comparison.measured import EV, GEV, T_NOW
from theory import borrowed, cosmology, running, solution
from theory.solution import Solution


@contextmanager
def left_out(*names):
    """while such a block runs, these borrowed entries are zero."""
    old = {name: borrowed.FACTOR[name] for name in names}
    borrowed.FACTOR.update(dict.fromkeys(names, 0.0))
    try:
        yield
    finally:
        borrowed.FACTOR.update(old)


@contextmanager
def last_left_out(*names, module=borrowed):
    """the same for functions that give two orders, without the second."""
    old = {name: getattr(module, name) for name in names}
    for name, f in old.items():
        setattr(module, name, lambda *a, f=f: (*f(*a)[:-1], 0.0))
    try:
        yield
    finally:
        for name, f in old.items():
            setattr(module, name, f)


@contextmanager
def added(module, name, more):
    """the same for a function, with a constant added."""
    old = getattr(module, name)
    setattr(module, name, lambda *a, **k: old(*a, **k) + more)
    try:
        yield
    finally:
        setattr(module, name, old)


STEPS_OF_QCD = ('step_a_34', 'step_m_34')
RUNNING_OF_QCD = ('beta_45', 'gamma_45')
# (what is done, how, the shift of the solution)
ORDERS = (('QCD: the fifth loop of the running, the fourth of the steps',
           last_left_out(*RUNNING_OF_QCD, *STEPS_OF_QCD), {}),
          ('  of these, the running alone', last_left_out(*RUNNING_OF_QCD), {}),
          ('  of these, the steps alone', last_left_out(*STEPS_OF_QCD), {}),
          ('the Standard Model: the third loop of the running', left_out('sm_three'), {}),
          ('  the fourth loop', left_out('four_loops'), {}), ('1/alpha: its two-loop electroweak matching',
        left_out('alpha_two'), {}), ('the weak angle: its two-loop matching at the top', left_out('angle_two'),
                                     {}), ("the vev: the electron's cloud at two loops", left_out('cloud_two'),
                                           {}), ("the vev: the field's running at three loops",
                                                 last_left_out('higgs_field_23'), {}),
          ('lambda at the top: another two loops, -2.4e-5', added(borrowed, 'higgs_quartic', -2.4e-5), {}),
          ('the top and the bottom: their weak clouds at second order',
           left_out('weak_two_top', 'weak_two_bottom'), {}), ('the pole of the top: the fourth loop',
        last_left_out('pole_234'), {}), ('the W: the third order', left_out('w_third'), {}),
          ('1e-4 in the weak angle at the bit scale', added(solution, 'tick_angle', 1e-4), {}),
          ("the hadrons' share of alpha, +1e-4", left_out(), dict(hadrons=1e-4)),
          ("the quarks' masses, +1e-3", left_out(), dict(quark=1e-3)),
          ("the nucleon in the lattice's unit, +1%", left_out(), dict(nucleon=0.01)))
RELATIVE = ('alpha_s', 'Lambda3/m_N', 'Dm31')


def seen(s):
    """the values of one solution."""
    sky = cosmology.Sky(s)
    return {'alpha_s': s.alpha_s, 'Lambda3/m_N': s.lam3_mN, 'sin2': s.s2, 'M_Z': s.MZ*GEV, 'M_W': s.MW*GEV,
            'v': s.v*GEV, 'm_H': s.Mh*GEV, 'm_t': s.Mt*GEV, 'm_s': s.quark_mass('s', 2/GEV)*1e3*GEV,
            'Dm31': s.nu['D31']*EV**2*1e3, 'omega_c': sky.oc, '100 theta': 100*sky.look(T_NOW)['theta']}


def main():
    base = Solution()
    base = Solution(near=base)
    ours = seen(base)
    print('%-60s' % '' + ''.join('%12s' % k for k in ours))
    print('%-60s' % 'ours' + ''.join('%12.7g' % x for x in ours.values()))
    for name, how, shift in ORDERS:
        with how:
            running.forget_reference()
            now = seen(Solution(near=base, shift=shift))
        running.forget_reference()
        print('%-60s' % name + ''.join('%12.2g' % (log(now[k]/x) if k in RELATIVE else now[k] - x)
                                       for k, x in ours.items()), flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
