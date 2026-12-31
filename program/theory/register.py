"""register: where the derivation of each constant hands over its value (Supplement, Sec. Reproduction, Independence).

A derivation ends with out(name, value), and every later formula takes what comes back, which is the value itself.
checks/what_rests.py can put another value into HELD, to find which constant takes the value of which. The derivation
of a held constant still gives its own value, in OWN, and all others take the held one. So a constant takes nothing
from another but its value. Values are in units of m_e, and G stands as G m_e^2.
"""
HELD, OWN = {}, {}
PLACE = {}  # 'quarks': the energy at which held quark masses are quoted, in the place of 2 GeV


def out(name, value):
    """the last line of a derivation: returns what the others use."""
    OWN[name] = value
    return HELD.get(name, value)


def held(*names):
    """whether one of these values is given from outside."""
    return any(name in HELD for name in names)
