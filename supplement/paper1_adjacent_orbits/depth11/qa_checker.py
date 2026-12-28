#!/usr/bin/env python3
"""Independent checker for 3-adic weight-table certificates (independent check).

Written by an independent checker from SPEC.md and Appendix A of the merged paper
(appendices.tex, lines 1-70) only. It does not import, call or copy any author program
(build_table.py, verify_table.py) and was written before reading their outputs.

All certificate decisions use exact Python integers. Decimal arithmetic is used only for
informational quantities (log2 of growth factors, growth with unrounded constants), which
are printed but never enter a pass/fail decision.

Certificate (depth k, modulus M = 3^k, check range N = 3^(k+1)):
  C0 format     : exactly M lines "i w(i)\\n", i = 0..M-1, ASCII decimals, no leading zeros
  C1 zero pattern: w(y) = 0  iff  3 | y          (0 <= y < M)
  C2 bound       : w(y) < W                     (0 <= y < M)
  C3 rounding    : A^q 2^p <= D^q  and  B^q 2^p <= 3^p D^q,  where s0 = p/q
  C4 main        : R w_y <= A w_{2y} + [y = 2 mod 3] B w_{(2y-1)/3}   (0 <= y < N),
                   with w_z := w(z mod M)
  C5 growth      : R > D  and  R^b > 2^a D^b,  where s* - s0 = a/b > 0
"""
import argparse
import hashlib
import random
import re
import sys
from decimal import Decimal, getcontext
from fractions import Fraction

LINE_RE = re.compile(rb"(0|[1-9][0-9]*) (0|[1-9][0-9]*)")


def iroot(x, n):
    """Largest integer r >= 0 with r^n <= x (exact, binary search)."""
    if x < 0:
        raise ValueError("negative radicand")
    lo, hi = 0, 1
    while hi ** n <= x:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** n <= x:
            lo = mid
        else:
            hi = mid
    return lo


def parse_table(data, M):
    """Strict parser. Returns (w, list_of_format_errors). w is None if unusable."""
    errs = []
    if data.startswith(b"\xef\xbb\xbf"):
        errs.append("byte-order mark present")
    if b"\r" in data:
        errs.append("carriage return present")
    try:
        data.decode("ascii")
    except UnicodeDecodeError:
        errs.append("non-ASCII byte present")
    if not data.endswith(b"\n"):
        errs.append("file does not end with a line feed")
    parts = data.split(b"\n")
    if parts[-1] == b"":
        parts = parts[:-1]
    else:
        errs.append("bytes after the last line feed")
    if len(parts) != M:
        errs.append("line count %d != M = %d" % (len(parts), M))
    w = [None] * M
    bad_lines = 0
    for i, line in enumerate(parts):
        m = LINE_RE.fullmatch(line)
        if m is None:
            bad_lines += 1
            if bad_lines <= 5:
                errs.append("line %d malformed: %r" % (i, line[:40]))
            continue
        idx = int(m.group(1))
        if idx != i:
            bad_lines += 1
            if bad_lines <= 5:
                errs.append("line %d carries index %d" % (i, idx))
            continue
        if i < M:
            w[i] = int(m.group(2))
    if bad_lines > 5:
        errs.append("... %d malformed lines in total" % bad_lines)
    if any(v is None for v in w):
        return None, errs
    return w, errs


def c4_scan(w, M, N, A, B, R, D):
    """Exact scan of C4 over 0 <= y < N.

    Returns dict with violation count, first violations, the tightest y (minimal
    rhs/(D*w_y) over w_y > 0), the exact minimal ratio, the largest admissible integer R,
    and the number of failures with R+1.
    """
    viol = 0
    first_viol = []
    best_y = None
    best_num = None  # rhs at best_y
    best_den = None  # w_y at best_y
    tied = []
    fail_r1 = 0
    R1 = R + 1
    r_max = None
    for y in range(N):
        wy = w[y % M]
        rhs = A * w[(2 * y) % M]
        if y % 3 == 2:
            rhs += B * w[((2 * y - 1) // 3) % M]
        if R * wy > rhs:
            viol += 1
            if len(first_viol) < 10:
                first_viol.append(y)
        if R1 * wy > rhs:
            fail_r1 += 1
        if wy > 0:
            fl = rhs // wy
            if r_max is None or fl < r_max:
                r_max = fl
            if best_y is None:
                best_y, best_num, best_den, tied = y, rhs, wy, [y]
            else:
                lhs_c = rhs * best_den
                rhs_c = best_num * wy
                if lhs_c < rhs_c:
                    best_y, best_num, best_den, tied = y, rhs, wy, [y]
                elif lhs_c == rhs_c:
                    tied.append(y)
    ratio = Fraction(best_num, D * best_den) if best_y is not None else None
    return {
        "violations": viol,
        "first_violations": first_viol,
        "tight_y": best_y,
        "tight_ties": tied,
        "tight_rhs": best_num,
        "tight_wy": best_den,
        "ratio": ratio,
        "r_max": r_max,
        "fail_R_plus_1": fail_r1,
    }


def c4_lift_scan(w, M, k, A, B, R):
    """Second, structurally different evaluation of C4: loop over residues r mod M and
    use the three lifts x_i = (2r-1)/3 + 2 i 3^(k-1), i = 0,1,2 (for r = 2 mod 3).
    Returns the number of residues r that violate."""
    step = 2 * 3 ** (k - 1)
    viol = 0
    for r in range(M):
        rhs = A * w[(2 * r) % M]
        if r % 3 == 2:
            x0 = (2 * r - 1) // 3
            rhs += B * min(w[(x0 + i * step) % M] for i in range(3))
        if R * w[r] > rhs:
            viol += 1
    return viol


def periodicity_spot_check(w, M, N, A, B, seed=20261228, samples=200000, ymax=10 ** 15):
    """Empirical check that both sides of C4 at y equal those at y mod N."""
    rng = random.Random(seed)
    mism = 0

    def sides(y):
        rhs_a = A * w[(2 * y) % M]
        rhs_b = B * w[((2 * y - 1) // 3) % M] if y % 3 == 2 else 0
        return w[y % M], rhs_a + rhs_b

    for _ in range(samples):
        y = rng.randrange(N, ymax)
        if sides(y) != sides(y % N):
            mism += 1
    return mism


def check(data, k, s0, sstar, A, B, R, D, W, quick=False, expected_sha=None):
    """Run all checks. Returns (ok, results dict)."""
    M = 3 ** k
    N = 3 ** (k + 1)
    res = {"M": M, "N": N, "k": k}
    res["sha256"] = hashlib.sha256(data).hexdigest()
    res["size"] = len(data)
    res["sha_ok"] = (expected_sha is None) or (res["sha256"] == expected_sha)
    w, ferrs = parse_table(data, M)
    res["format_errors"] = ferrs
    res["format_ok"] = not ferrs
    if w is None:
        res["ok"] = False
        return False, res
    # C1
    c1_bad = [y for y in range(M) if (w[y] == 0) != (y % 3 == 0)]
    res["c1_violations"] = len(c1_bad)
    res["c1_first"] = c1_bad[:10]
    # C2
    c2_bad = [y for y in range(M) if not (0 <= w[y] < W)]
    res["c2_violations"] = len(c2_bad)
    res["c2_first"] = c2_bad[:10]
    wmax = max(w)
    res["max_entry"] = wmax
    res["max_entry_at"] = [y for y in range(M) if w[y] == wmax]
    nz = [v for v in w if v > 0]
    res["min_nonzero"] = min(nz) if nz else None
    res["w1"], res["w2"], res["wlast"] = w[1], w[2], w[M - 1]
    # C3
    p, q = s0.numerator, s0.denominator
    res["c3_A"] = A ** q * 2 ** p <= D ** q
    res["c3_B"] = B ** q * 2 ** p <= 3 ** p * D ** q
    res["A_max"] = iroot(D ** q // 2 ** p, q)
    res["B_max"] = iroot((3 ** p * D ** q) // 2 ** p, q)
    # C4
    scan = c4_scan(w, M, N, A, B, R, D)
    res.update({"c4_" + key: val for key, val in scan.items()})
    if not quick:
        res["c4_lift_violations"] = c4_lift_scan(w, M, k, A, B, R)
        res["periodicity_mismatches"] = periodicity_spot_check(w, M, N, A, B)
        # direct scan over three full periods [0, 3N) as an extra empirical confirmation
        res["c4_violations_0_3N"] = c4_scan(w, M, 3 * N, A, B, R, D)["violations"]
    # C5
    delta = sstar - s0
    a, b = delta.numerator, delta.denominator
    res["delta"] = delta
    res["c5_R_gt_D"] = R > D
    res["c5_growth"] = (delta > 0) and (R ** b > 2 ** a * D ** b)
    # informational: exponents (Decimal, 50 digits)
    getcontext().prec = 50
    ln2 = Decimal(2).ln()

    def log2(x):
        return x.ln() / ln2

    s0d = Decimal(s0.numerator) / Decimal(s0.denominator)
    res["sup_exponent_from_R"] = s0d + log2(Decimal(R) / Decimal(D))
    ratio = res["c4_ratio"]
    res["sup_exponent_from_ratio"] = s0d + log2(Decimal(ratio.numerator) / Decimal(ratio.denominator))
    if not quick:
        # growth with unrounded constants 2^(-s0) and (3/2)^(s0) (informational only)
        ca = (-s0d * ln2).exp()
        cb = (s0d * (Decimal(3) / Decimal(2)).ln()).exp()
        best = None
        best_y = None
        for y in range(N):
            wy = w[y % M]
            if wy == 0:
                continue
            rhs = ca * w[(2 * y) % M]
            if y % 3 == 2:
                rhs += cb * w[((2 * y - 1) // 3) % M]
            val = rhs / wy
            if best is None or val < best:
                best, best_y = val, y
        res["exact_const_growth"] = best
        res["exact_const_growth_y"] = best_y
        res["exact_const_exponent"] = s0d + log2(best)
    ok = (res["sha_ok"] and res["format_ok"] and res["c1_violations"] == 0
          and res["c2_violations"] == 0 and res["c3_A"] and res["c3_B"]
          and res["c4_violations"] == 0 and res["c5_R_gt_D"] and res["c5_growth"])
    if not quick:
        ok = ok and res["c4_lift_violations"] == 0 and res["c4_violations_0_3N"] == 0
    res["ok"] = ok
    return ok, res


def frac(s):
    return Fraction(s)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("table")
    ap.add_argument("--k", type=int, required=True, help="depth: modulus M = 3^k")
    ap.add_argument("--s0", type=frac, required=True)
    ap.add_argument("--sstar", type=frac, required=True)
    ap.add_argument("--A", type=int, required=True)
    ap.add_argument("--B", type=int, required=True)
    ap.add_argument("--R", type=int, required=True)
    ap.add_argument("--D", type=int, default=10 ** 6)
    ap.add_argument("--Wbits", type=int, required=True, help="entries must be < 2^Wbits")
    ap.add_argument("--sha256", default=None, help="expected SHA-256 (hex)")
    args = ap.parse_args()
    data = open(args.table, "rb").read()
    ok, r = check(data, args.k, args.s0, args.sstar, args.A, args.B, args.R, args.D,
                  2 ** args.Wbits, expected_sha=args.sha256)
    P = print
    P("table              :", args.table)
    P("parameters         : k=%d M=%d N=%d s0=%s s*=%s A=%d B=%d R=%d D=%d W=2^%d"
      % (args.k, r["M"], r["N"], args.s0, args.sstar, args.A, args.B, args.R, args.D, args.Wbits))
    P("size (bytes)       :", r["size"])
    P("sha256             :", r["sha256"])
    P("sha256 expected    :", args.sha256, "->", "MATCH" if r["sha_ok"] else "MISMATCH")
    P("format (C0)        :", "OK" if r["format_ok"] else "FAIL %s" % r["format_errors"])
    if "c1_violations" not in r:
        P("RESULT             : FAIL (table unreadable)")
        sys.exit(1)
    P("C1 zero pattern    : violations=%d first=%s" % (r["c1_violations"], r["c1_first"]))
    P("C2 bound           : violations=%d first=%s" % (r["c2_violations"], r["c2_first"]))
    P("   max entry       : %d at y=%s ; min nonzero %d ; w(1)=%d w(2)=%d w(M-1)=%d"
      % (r["max_entry"], r["max_entry_at"][:5], r["min_nonzero"], r["w1"], r["w2"], r["wlast"]))
    P("C3 A/D <= 2^-s0    :", r["c3_A"], "(largest admissible A = %d)" % r["A_max"])
    P("C3 B/D <= 1.5^s0   :", r["c3_B"], "(largest admissible B = %d)" % r["B_max"])
    P("C4 main, 0<=y<N    : violations=%d first=%s" % (r["c4_violations"], r["c4_first_violations"]))
    P("C4 via lifts (mod M): violating residues=%d" % r["c4_lift_violations"])
    P("C4 direct 0<=y<3N  : violations=%d" % r["c4_violations_0_3N"])
    P("periodicity check  : %d mismatches in 200000 random y in [N, 1e15)" % r["periodicity_mismatches"])
    y = r["c4_tight_y"]
    M = r["M"]
    P("tightest C4        : y=%d (y mod M=%d, y mod 3=%d); all minimisers y=%s"
      % (y, y % M, y % 3, r["c4_tight_ties"][:10]))
    P("   w_y=%d rhs=%d slack rhs-R*w_y=%d" % (r["c4_tight_wy"], r["c4_tight_rhs"],
                                             r["c4_tight_rhs"] - args.R * r["c4_tight_wy"]))
    P("   exact growth    : %s = %s" % (r["c4_ratio"], Decimal(r["c4_ratio"].numerator) / Decimal(r["c4_ratio"].denominator)))
    P("   largest integer R satisfying C4 = %d ; failures with R+1 = %d" % (r["c4_r_max"], r["c4_fail_R_plus_1"]))
    P("C5 R > D           :", r["c5_R_gt_D"])
    P("C5 R/D > 2^(s*-s0) :", r["c5_growth"], "(s*-s0 = %s)" % r["delta"])
    P("info: sup exponent s0+log2(R/D)          = %s" % format(r["sup_exponent_from_R"], ".12f"))
    P("info: sup exponent s0+log2(exact growth) = %s" % format(r["sup_exponent_from_ratio"], ".12f"))
    P("info: growth with unrounded constants    = %s at y=%d -> exponent %s"
      % (format(r["exact_const_growth"], ".12f"), r["exact_const_growth_y"], format(r["exact_const_exponent"], ".12f")))
    P("RESULT             :", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
