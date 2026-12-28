#!/usr/bin/env python3
"""Exact verification of the depth-11 weight-table certificate (internal audit).

Pure Python, exact integer arithmetic only (no numpy; no floating point in any pass/fail
decision). Written from SPEC.md, independently of build_table.py (it shares no code with it,
with the project scripts, or with the referee's script).

Declared certificate (SPEC.md):
  k = 11, M = 3^11 = 177147, check range 0 <= y < 3^12 = 531441,
  s0 = 21/25, D = 10^6, A = 558643, B = 1405777, R = 1000484, W = 2^32,
  declared exponent s* = 4203/5000 = s0 + 3/5000.
Checks:
  F   file format: exactly M lines "y w" (y = 0..M-1 in order, decimal, no leading zeros), LF-terminated
  C1  w_y = 0 if and only if 3 | y            (0 <= y < M)
  C2  0 <= w_y < W                             (0 <= y < M)
  C3  A^25 * 2^21 <= D^25   and   B^25 * 2^21 <= 3^21 * D^25
  C4  R * w[y mod M] <= A * w[2y mod M] + [y = 2 mod 3] * B * w[((2y-1)/3) mod M]   for 0 <= y < 3^12
  C5  R > D   and   R^5000 > 2^3 * D^5000      (i.e. R/D > 1 and R/D > 2^(s*-s0))
Also reported: the tightest constraints, the exact growth min_y rhs/(D w_y) as a fraction,
a redundant pass of C4 over 0 <= y < 3^13, an informational growth with the exact
(irrational) constants, negative controls (corrupted inputs must be rejected) and, if a
second table is given, a positive control: the same checks with the depth-8 constants of
Appendix A applied to the supplement table weight_table_mod6561.txt.
Usage: nice -n 19 python3 -I verify_table.py weight_table_mod177147.txt [weight_table_mod6561.txt] > verify_table.out
"""
import sys, re, hashlib, time, math
from fractions import Fraction
from decimal import Decimal, getcontext

# The depth-11 certificate declared in SPEC.md.
CERT11 = dict(name="depth 11", k=11, s0=(21, 25), D=10 ** 6, A=558643, B=1405777,
              R=1000484, W=2 ** 32, sstar_minus_s0=(3, 5000),
              sha256="bc36367e33047a10f9c32bdc3de4d1df1c4753ecbdc2f5ef55eebcedccf3ca7e")
# Appendix A (depth 8), used only as a positive control of this checker.
CERT8 = dict(name="depth 8 (Appendix A)", k=8, s0=(4, 5), D=10 ** 6, A=574349, B=1383161,
             R=1000900, W=2 ** 20, sstar_minus_s0=(1, 1000),
             sha256="c76bc837c805369a79176f6f3d0f148f59c9d2524a7d1f7bbc261c3679af118e")

LINE = re.compile(r"(0|[1-9][0-9]*) (0|[1-9][0-9]*)")


def parse(data, M):
    """Return the table as a list, or raise ValueError on any format deviation."""
    text = data.decode("ascii")
    if not text.endswith("\n"):
        raise ValueError("file does not end with LF")
    lines = text[:-1].split("\n")
    if len(lines) != M:
        raise ValueError("expected %d lines, found %d" % (M, len(lines)))
    tab = []
    for i, ln in enumerate(lines):
        m = LINE.fullmatch(ln)
        if m is None:
            raise ValueError("bad line %d: %r" % (i, ln[:40]))
        if int(m.group(1)) != i:
            raise ValueError("line %d carries index %s" % (i, m.group(1)))
        tab.append(int(m.group(2)))
    return tab


def check_pattern(tab, c):
    """C1 and C2: numbers of violations."""
    M = 3 ** c["k"]
    bad1 = sum(1 for y in range(M) if (tab[y] == 0) != (y % 3 == 0))
    bad2 = sum(1 for y in range(M) if not (0 <= tab[y] < c["W"]))
    return bad1, bad2


def check_constants(c, A, B):
    """C3: A/D <= 2^(-p/q) and B/D <= (3/2)^(p/q), s0 = p/q, as integer comparisons."""
    p, q, D = c["s0"][0], c["s0"][1], c["D"]
    return (A ** q * 2 ** p <= D ** q, B ** q * 2 ** p <= 3 ** p * D ** q)


def check_growth(c, R):
    """C5: R/D > 1 and (R/D)^q > 2^p where s* - s0 = p/q."""
    p, q, D = c["sstar_minus_s0"][0], c["sstar_minus_s0"][1], c["D"]
    return (R > D, R ** q > 2 ** p * D ** q)


def check_main(tab, c, A, B, R, ylimit, ntight=0):
    """C4 over 0 <= y < ylimit. Returns (violations, tightest [(ratio, y)])."""
    M, D = 3 ** c["k"], c["D"]
    bad = 0
    tight = []
    for y in range(ylimit):
        wy = tab[y % M]
        v = A * tab[(2 * y) % M]
        if y % 3 == 2:
            v += B * tab[((2 * y - 1) // 3) % M]
        if R * wy > v:
            bad += 1
        if ntight and wy > 0:
            tight.append((Fraction(v, D * wy), y))
    if ntight:
        tight.sort()
        tight = tight[:ntight]
    return bad, tight


def full_check(tab, c, A=None, B=None, R=None):
    """C1-C5 on 0 <= y < 3^(k+1); returns (ok, details)."""
    A = c["A"] if A is None else A
    B = c["B"] if B is None else B
    R = c["R"] if R is None else R
    b1, b2 = check_pattern(tab, c)
    c3 = check_constants(c, A, B)
    c5 = check_growth(c, R)
    b4, _ = check_main(tab, c, A, B, R, 3 ** (c["k"] + 1))
    ok = (b1 == 0 and b2 == 0 and all(c3) and all(c5) and b4 == 0)
    return ok, dict(C1=b1, C2=b2, C3=c3, C4=b4, C5=c5)


def run(path, c, extended):
    k, D, A, B, R = c["k"], c["D"], c["A"], c["B"], c["R"]
    M, N = 3 ** k, 3 ** (k + 1)
    data = open(path, "rb").read()
    sha = hashlib.sha256(data).hexdigest()
    print("[%s] file %s" % (c["name"], path))
    print("  sha256 %s  matches declared: %s" % (sha, sha == c["sha256"]))
    tab = parse(data, M)
    print("F  format: %d lines, indices 0..%d in order: OK" % (len(tab), M - 1))
    print("   constants: k=%d M=3^k=%d range 0<=y<3^(k+1)=%d  s0=%d/%d D=%d A=%d B=%d R=%d W=2^%d  s*-s0=%d/%d"
          % (k, M, N, c["s0"][0], c["s0"][1], D, A, B, R, c["W"].bit_length() - 1,
             c["sstar_minus_s0"][0], c["sstar_minus_s0"][1]))
    b1, b2 = check_pattern(tab, c)
    print("C1 zero pattern (w_y = 0 iff 3 | y): violations %d" % b1)
    print("C2 bound 0 <= w_y < W: violations %d;  max entry %d;  min nonzero entry %d"
          % (b2, max(tab), min(t for t in tab if t > 0)))
    c3 = check_constants(c, A, B)
    print("C3 A/D <= 2^(-s0): %s;  B/D <= (3/2)^s0: %s" % c3)
    print("   (maximality, informational) A+1 passes: %s;  B+1 passes: %s" % check_constants(c, A + 1, B + 1))
    b4, tight = check_main(tab, c, A, B, R, N, ntight=5)
    print("C4 main inequality, 0 <= y < %d: violations %d" % (N, b4))
    print("   tightest constraints (ratio rhs/(D*w_y); exact fraction, printed to 12 places):")
    for fr, y in tight:
        x = ((2 * y - 1) // 3) % M if y % 3 == 2 else "-"
        print("     y = %7d  y mod 3 = %d  y mod M = %6d  2y mod M = %6d  x mod M = %s  ratio %.12f"
              % (y, y % 3, y % M, (2 * y) % M, x, fr.numerator / fr.denominator))
    rho = tight[0][0]
    print("   exact growth of the table rho_tab = min_y rhs/(D w_y) = %d/%d" % (rho.numerator, rho.denominator))
    print("   rho_tab >= R/D: %s;  rho_tab >= (R+1)/D: %s" % (rho >= Fraction(R, D), rho >= Fraction(R + 1, D)))
    b4r, _ = check_main(tab, c, A, B, R, 3 ** (k + 2))
    print("C4 redundant pass over 0 <= y < 3^(k+2) = %d: violations %d" % (3 ** (k + 2), b4r))
    c5 = check_growth(c, R)
    print("C5 R > D: %s;  (R/D)^%d > 2^%d: %s"
          % (c5[0], c["sstar_minus_s0"][1], c["sstar_minus_s0"][0], c5[1]))
    ok = (sha == c["sha256"] and b1 == 0 and b2 == 0 and all(c3) and b4 == 0 and b4r == 0 and all(c5))
    if not extended:
        print("   float exponents (informational): s0+log2(rho_tab) = %.8f"
              % (c["s0"][0] / c["s0"][1] + math.log2(rho.numerator / rho.denominator)))
        print("RESULT [%s]: %s" % (c["name"], "PASS" if ok else "FAIL"))
        return ok, tab, data, tight

    mbest = 0
    for m in range(1, 20):
        if R ** 10000 > 2 ** m * D ** 10000:
            mbest = m
        else:
            break
    print("   (informational) largest m with (R/D)^10000 > 2^m: m = %d, so every s* <= s0 + %d/10000 is admissible"
          % (mbest, mbest))
    getcontext().prec = 40
    p, q = c["s0"]
    e2 = Decimal(2) ** (Decimal(-p) / Decimal(q))
    e3 = (Decimal(3) / Decimal(2)) ** (Decimal(p) / Decimal(q))
    g = None
    for y in range(N):
        wy = tab[y % M]
        if wy == 0:
            continue
        v = e2 * tab[(2 * y) % M]
        if y % 3 == 2:
            v += e3 * tab[((2 * y - 1) // 3) % M]
        qv = v / wy
        if g is None or qv < g:
            g = qv
    print("   (informational, 40-digit decimal, not part of the certificate) growth with the exact constants"
          " 2^(-s0), (3/2)^s0: %.12f" % g)
    print("   float exponents (informational): s0+log2(rho_tab) = %.8f, s0+log2(R/D) = %.8f"
          % (p / q + math.log2(rho.numerator / rho.denominator), p / q + math.log2(R / D)))
    print("RESULT [%s]: certificate %s" % (c["name"], "VALID" if ok else "INVALID"))
    return ok, tab, data, tight


def negative_controls(tab, data, c, tight):
    print("negative controls on the depth-11 table (each must be detected):")
    allok = True
    M, W, A, B, R = 3 ** c["k"], c["W"], c["A"], c["B"], c["R"]
    y_t = tight[0][1] % M

    def report(name, detected):
        nonlocal allok
        allok &= detected
        print("   %-64s %s" % (name, "detected" if detected else "NOT DETECTED"))

    t = list(tab); t[y_t] += (t[y_t] + 999) // 1000
    okc, det = full_check(t, c)
    report("raise tightest entry w[%d] by 0.1%%  -> C4 violations %d" % (y_t, det["C4"]), not okc and det["C4"] > 0)
    t = list(tab); t[1] = 0
    okc, det = full_check(t, c)
    report("set live entry w[1] = 0  -> C1 violations %d" % det["C1"], not okc and det["C1"] > 0)
    t = list(tab); t[3] = 1
    okc, det = full_check(t, c)
    report("set entry w[3] = 1 (3 | 3)  -> C1 %d, C4 %d" % (det["C1"], det["C4"]), not okc and det["C1"] > 0)
    t = list(tab); t[2] = W
    okc, det = full_check(t, c)
    report("set entry w[2] = W = 2^32  -> C2 violations %d" % det["C2"], not okc and det["C2"] > 0)
    okc, det = full_check(tab, c, R=R + 1)
    report("declare R+1 = %d  -> C4 violations %d" % (R + 1, det["C4"]), not okc and det["C4"] > 0)
    okc, det = full_check(tab, c, A=A + 1)
    report("declare A+1 = %d  -> C3 = %s" % (A + 1, det["C3"]), not okc and not det["C3"][0])
    okc, det = full_check(tab, c, B=B + 1)
    report("declare B+1 = %d  -> C3 = %s" % (B + 1, det["C3"]), not okc and not det["C3"][1])
    try:
        parse(data.replace(b"\n5 ", b"\n6 ", 1), M); detected = False
    except ValueError:
        detected = True
    report("corrupt the index of line 5  -> parse error", detected)
    try:
        parse(data[:-1], M); detected = False
    except ValueError:
        detected = True
    report("remove the final LF  -> parse error", detected)
    print("negative controls: %s" % ("all detected" if allok else "SOME NOT DETECTED"))
    return allok


def main():
    t0 = time.time()
    ok, tab, data, tight = run(sys.argv[1], CERT11, extended=True)
    nc = negative_controls(tab, data, CERT11, tight)
    pc = True
    if len(sys.argv) > 2:
        print("positive control: the same checker with the Appendix A constants on the depth-8 table")
        pc, _, _, _ = run(sys.argv[2], CERT8, extended=False)
    print("SUMMARY: depth-11 certificate %s; negative controls %s; positive control %s"
          % ("VALID" if ok else "INVALID", "OK" if nc else "FAILED",
             ("OK" if pc else "FAILED") if len(sys.argv) > 2 else "not run"))
    print("elapsed %.1f s" % (time.time() - t0))
    sys.exit(0 if (ok and nc and pc) else 1)


if __name__ == "__main__":
    main()
