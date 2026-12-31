"""Sums, sets, and parts of the censuses that check one another (Secs. S4, S10, S11, S13, and S14, and two
tables).
"""
import math

from ledger import close, same


same('what-ends-allow', 'sets of up to six ends of four types', 210, math.comb(10, 4))
same('conservation-per-act', 'swaps on qubits alone and on qutrits alone', 86856, 51912 + 34944)
same('flip', 'flips from member to member, at the weak dock and at the singlet dock', 1121, 736 + 385)
same('flip', 'flips in all', 1149, 1121 + 28)
same('acts-squares', 'swaps that the rank rule leaves', 45424, 284680 - 239256)
same('exchanges', 'electromagnetic swaps', 2160, 912 + 1248)
same('what-exchanges-carry', 'electromagnetic swaps of the second walk', 12100, 4420 + 7680)
same('carriers-carriers', 'color swaps of the three orbits over 13', (486, 1152, 648),
     (6318//13, 14976//13, 8424//13))
same('carriers-carriers', 'those that consume a gluon', (5832, 13824, 7776), (486*12, 1152*12, 648*12))
same('acts-squares', 'W pairs moved along a (2,3) link, a third of those on a tick', 25460, 76380//3)
same('nine-records', 'outcomes of two like measurements at the qutrit', 136, 16*17//2)
same('nine-records', 'the same as ways', 136, 36*3 + 28)
same('nine-records', 'without the like ones', 120, 16*15//2)
same('nine-records', 'four ways each', 144, 36*4)
same('count-by-slots', 'even and odd records of a solid edge of 8', (36, 28), (8*9//2, 8*7//2))
same('count-by-slots', 'of 3', (6, 3), (3*4//2, 3*2//2))
same('count-by-slots', 'pairs of a dashed edge', 24, 2*8*3//2)
same('why-whole-r', 'the sizes', (79, 48, 42, 3), (28 + 24 + 24 + 3, 48, 36 + 6, 3))
same('mat-matchings', 'orders of the two groups', (32, 384), (2*4**2, 6*4**3))
same('under-acts', 'color swaps that the rings would refuse', (486, 1152, 648), (54*9, 128*9, 72*9))
same('contact-census', 'three generations with a string and without: products of the pieces', (75, 225),
     (5*15, 15*15))
close()
