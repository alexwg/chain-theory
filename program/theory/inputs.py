"""inputs: all that the theory takes in, clause by clause, with our estimate of its price in bits (tab:readings;
Sec. Inputs).

The postulate: "Everything, every boundary, and every change is made of entangled qudit pairs, distinguished and
weighted only by entanglement swaps, whose number, place, order, and ways all count. In the beginning, pairs had
no place."
"""
from math import log2

# (clause of the postulate, what it says, price in bits). A price is log2 of the number of distinct answers to the
# question that the clause settles.
INPUTS = (
    ('Everything, every boundary, and every change is made of entangled qudit pairs',
     'at every boundary, the chance of an outcome is a share of the ways of its pairs', 1.0),
    ('distinguished and weighted only by entanglement swaps',
     'what no swap distinguishes or weighs counts alike, and nothing is there that nothing calls for', 2.0),
    ('whose number counts',
     'a number that no count gives is the one at which swaps find the most, one at a time', log2(5)),
    ('whose place counts',
     'a closed qubit responds to the weak force at its own place', 1.0),
    ('whose order counts',
     'two swaps whose two orders differ by a phase are two networks in these orders, one step of the phase apart, '
     'one way round', 1.0),
    ('whose ways count',
     'swaps find bodies and light whole, and each way across counts as one', log2(5) + 1.0),
    ('In the beginning, pairs had no place',
     'the pairs of two qubits, the ticks, condense once: they share one state, the same everywhere', 1.0),
)

# what the inputs set in the formulas
QUBIT, QUTRIT, QUQUART = 2, 3, 4     # the dimensions of the qudits that enter; the postulate names none
SURE_MEASUREMENT = 1.0               # number: the chance that light which always comes back is found (eq:sure)
WEAK_RESPONSE = +1                   # place: the response of a closed qubit strengthens the weak force
PHASE_SENSE = +1                     # order: every phase advances one way round; J > 0 says which (lem:s-one-way-all)


def bits():
    """the price of all inputs together, in bits."""
    return sum(price for _, _, price in INPUTS)
