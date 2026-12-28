#!/usr/bin/env python3
"""Negative controls for qa_checker.py (independent check). Each variant corrupts the depth-11
certificate in one way, in memory only (no file is written), and the checker must FAIL.
Two boundary variants must still PASS. Written by the independent checker; uses only qa_checker.py.
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction  # noqa: E402

import qa_checker as qc  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
TABLE = os.path.join(HERE, "..", "weight_table_mod177147.txt")
K = 11
M = 3 ** K
N = 3 ** (K + 1)
BASE = dict(k=K, s0=Fraction(21, 25), sstar=Fraction(4203, 5000), A=558643, B=1405777,
            R=1000484, D=10 ** 6, W=2 ** 32)
SHA = "bc36367e33047a10f9c32bdc3de4d1df1c4753ecbdc2f5ef55eebcedccf3ca7e"

data0 = open(TABLE, "rb").read()
w0, errs = qc.parse_table(data0, M)
assert not errs and w0 is not None


def serialize(w):
    return b"".join(b"%d %d\n" % (i, v) for i, v in enumerate(w))


assert serialize(w0) == data0, "re-serialisation must reproduce the file byte for byte"


def with_entry(changes):
    w = list(w0)
    for idx, val in changes.items():
        w[idx] = val
    return serialize(w)


def replace_line(i, new_line):
    lines = data0.split(b"\n")
    lines[i] = new_line
    return b"\n".join(lines)


def summary(res):
    out = []
    if not res.get("sha_ok", True):
        out.append("sha mismatch")
    if not res["format_ok"]:
        out.append("format: %s" % "; ".join(res["format_errors"][:2]))
    if "c1_violations" in res:
        if res["c1_violations"]:
            out.append("C1 viol=%d at %s" % (res["c1_violations"], res["c1_first"][:3]))
        if res["c2_violations"]:
            out.append("C2 viol=%d at %s" % (res["c2_violations"], res["c2_first"][:3]))
        if not res["c3_A"]:
            out.append("C3(A) false")
        if not res["c3_B"]:
            out.append("C3(B) false")
        if res["c4_violations"]:
            out.append("C4 viol=%d first=%s" % (res["c4_violations"], res["c4_first_violations"][:3]))
        if res.get("c4_lift_violations"):
            out.append("C4-lift viol=%d" % res["c4_lift_violations"])
        if not res["c5_growth"]:
            out.append("C5 false")
    return ", ".join(out) if out else "all conditions hold"


variants = []
# --- SPEC section 7 suggestions -------------------------------------------------------
v = w0[57670]
variants.append(("w(57670) +0.1% (rounded up)", with_entry({57670: v + math.ceil(v / 1000)}), {}, "FAIL"))
variants.append(("w(1) = 0", with_entry({1: 0}), {}, "FAIL"))
variants.append(("w(3) = 1", with_entry({3: 1}), {}, "FAIL"))
variants.append(("w(2) = 2^32", with_entry({2: 2 ** 32}), {}, "FAIL"))
variants.append(("R + 1", data0, {"R": BASE["R"] + 1}, "FAIL"))
variants.append(("A + 1", data0, {"A": BASE["A"] + 1}, "FAIL"))
variants.append(("B + 1", data0, {"B": BASE["B"] + 1}, "FAIL"))
variants.append(("index of line 1000 changed to 1001", replace_line(1000, b"1001 %d" % w0[1000]), {}, "FAIL"))
variants.append(("final line feed removed", data0[:-1], {}, "FAIL"))
# --- additional controls chosen by the QA reviewer ------------------------------------
variants.append(("s* = 8407/10000 (s*-s0 = 7/10000)", data0, {"sstar": Fraction(8407, 10000)}, "FAIL"))
variants.append(("B = 0 (drop the preimage term)", data0, {"B": 0}, "FAIL"))
variants.append(("swap A and B", data0, {"A": BASE["B"], "B": BASE["A"]}, "FAIL"))
variants.append(("swap values w(1) <-> w(2)", with_entry({1: w0[2], 2: w0[1]}), {}, "FAIL"))
slack = BASE["A"] * w0[115340] - BASE["R"] * w0[57670]
dec_fail = -(-slack // BASE["A"])  # smallest decrement of w(115340) that breaks y = 57670
variants.append(("w(115340) - %d (just breaks tightest y)" % dec_fail,
                 with_entry({115340: w0[115340] - dec_fail}), {}, "FAIL"))
variants.append(("w(115340) - %d (boundary, must still hold)" % (dec_fail - 1),
                 with_entry({115340: w0[115340] - (dec_fail - 1)}), {}, "PASS"))
variants.append(("w(54674) + 1 = 2^32 (largest entry pushed over W)", with_entry({54674: 2 ** 32}), {}, "FAIL"))
variants.append(("leading zero in value of line 5", replace_line(5, b"5 0%d" % w0[5]), {}, "FAIL"))
variants.append(("trailing space on line 7", replace_line(7, b"7 %d " % w0[7]), {}, "FAIL"))
variants.append(("CRLF line endings", data0.replace(b"\n", b"\r\n"), {}, "FAIL"))
variants.append(("extra empty line at end", data0 + b"\n", {}, "FAIL"))
variants.append(("last line deleted", b"\n".join(data0.split(b"\n")[:-2]) + b"\n", {}, "FAIL"))
variants.append(("unmodified file (sanity)", data0, {}, "PASS"))

all_as_expected = True
print("Negative/boundary controls for the depth-11 certificate (k=11, M=%d, N=%d)" % (M, N))
print("slack at tightest y=57670: A*w(115340) - R*w(57670) = %d; A = %d -> decrement %d breaks it"
      % (slack, BASE["A"], dec_fail))
for name, data, override, expected in variants:
    params = dict(BASE)
    params.update(override)
    ok, res = qc.check(data, params["k"], params["s0"], params["sstar"], params["A"], params["B"],
                       params["R"], params["D"], params["W"], quick=False,
                       expected_sha=SHA if data is data0 else None)
    got = "PASS" if ok else "FAIL"
    flag = "as expected" if got == expected else "UNEXPECTED"
    if got != expected:
        all_as_expected = False
    print("- %-52s expected %s, got %s [%s]: %s" % (name, expected, got, flag, summary(res)))

# Informational: is the range N = 3^(k+1) really needed, i.e. are there residues r mod M with
# r = 2 (mod 3) whose binding lift is not i = 0 (so that checking only 0 <= y < M would not
# suffice in general)?
step = 2 * 3 ** (K - 1)
cnt = 0
for r in range(2, M, 3):
    x0 = (2 * r - 1) // 3
    vals = [w0[(x0 + i * step) % M] for i in range(3)]
    if vals[0] != min(vals):
        cnt += 1
print("info: residues r = 2 mod 3 whose minimal lift is not i=0: %d of %d" % (cnt, M // 3))
print("ALL CONTROLS AS EXPECTED" if all_as_expected else "SOME CONTROL UNEXPECTED")
sys.exit(0 if all_as_expected else 1)
