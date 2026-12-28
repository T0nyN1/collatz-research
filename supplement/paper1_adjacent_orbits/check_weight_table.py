#!/usr/bin/env python3
"""Standalone check of Lemma A.1 (certificate) from the plain-text table.

Checks, in exact integer arithmetic: w_y = 0 iff 3 | y; w_y < 2^20; and
  1000900 w_y <= 574349 w_{2y} + 1383161 [y = 2 mod 3] w_{(2y-1)/3}
for all 0 <= y < 3^10 (both sides depend only on y mod 3^9). Also reports the tightest ratio.
Usage: python3 -I check_weight_table.py weight_table_mod6561.txt
"""
import sys
from fractions import Fraction
w = {}
for line in open(sys.argv[1]):
    y, v = map(int, line.split()); w[y] = v
assert sorted(w) == list(range(6561))
W = lambda y: w[y % 6561]
bad = 0; best = None
for y in range(3**10):
    rhs = 574349 * W(2*y) + (1383161 * W((2*y - 1)//3) if y % 3 == 2 else 0)
    if (W(y) == 0) != (y % 3 == 0) or W(y) >= 2**20 or 1000900 * W(y) > rhs: bad += 1
    if W(y) > 0:
        r = Fraction(rhs, 10**6 * W(y))
        if best is None or r < best[0]: best = (r, y)
print("violations:", bad)
print("max w_y:", max(w.values()), " tightest y:", best[1], " ratio rhs/(10^6 w_y) = %.7f" % float(best[0]))
