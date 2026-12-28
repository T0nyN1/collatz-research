#!/usr/bin/env python3
"""Build an integer weight table modulo 3^11 for the weight-table certificate (Appendix A,
generalized to depth k), at s0 = 21/25 = 0.84.

Written for the internal audit, independently of the research code and of the referee's
script (only the general idea "damped power iteration, then round" is shared).

Certificate inequality (k = 11, M = 3^k, all y with 0 <= y < 3^(k+1)):
    R * w[y mod M] <= A * w[2y mod M] + [y = 2 mod 3] * B * w[((2y-1)/3) mod M]
with D = 10^6, A = largest integer with A^25 * 2^21 <= D^25        (A/D <= 2^(-21/25)),
               B = largest integer with B^25 * 2^21 <= 3^21 * D^25 (B/D <= (3/2)^(21/25)),
and R = largest integer for which the inequality holds for the table built here.

Method (floating point; the result is justified only by the exact check in verify_table.py):
  1. Damped power iteration for the monotone, positively homogeneous operator on tables
     indexed by y mod M (zero on 3 | y):
        (Op w)[y] = (A/D) w[2y] + [y = 2 mod 3] (B/D) min_{i=0,1,2} w[(2y-1)/3 + 2 i 3^(k-1)]
     (the minimum over the three lifts of y to residues mod 3^(k+1)), until the
     Collatz-Wielandt bounds min/max (Op w)/w agree to about 1e-15.
  2. Scale so that the largest entry is 2^32 - 1 and round to the nearest integer.
  3. Compute, in exact integer arithmetic, the largest R (denominator D) that the rounded
     table satisfies, and report it together with the floating-point growth.

Usage: nice -n 19 python3 -I build_table.py weight_table_mod177147.txt > build_table.out
Single-threaded; about 30 s on one core.
"""
import sys, math, hashlib, time, platform
import numpy as np

K = 11
M = 3 ** K
N = 3 ** (K + 1)
D = 10 ** 6
S0_NUM, S0_DEN = 21, 25          # s0 = 21/25 = 0.84
BITS = 32                         # entries < 2^BITS


def largest_A():
    # largest A with A^25 * 2^21 <= D^25
    a = int(D * 2.0 ** (-S0_NUM / S0_DEN)) + 2
    while a ** S0_DEN * 2 ** S0_NUM > D ** S0_DEN:
        a -= 1
    return a


def largest_B():
    # largest B with B^25 * 2^21 <= 3^21 * D^25
    b = int(D * 1.5 ** (S0_NUM / S0_DEN)) + 2
    while b ** S0_DEN * 2 ** S0_NUM > 3 ** S0_NUM * D ** S0_DEN:
        b -= 1
    return b


def main():
    out_path = sys.argv[1]
    t0 = time.time()
    A, B = largest_A(), largest_B()
    print("python", platform.python_version(), " numpy", np.__version__)
    print("k = %d, M = 3^k = %d, check range 0 <= y < 3^(k+1) = %d" % (K, M, N))
    print("s0 = %d/%d, D = %d, A = %d, B = %d" % (S0_NUM, S0_DEN, D, A, B))
    print("  A/D = %.9f vs 2^(-s0) = %.9f;  B/D = %.9f vs (3/2)^s0 = %.9f"
          % (A / D, 2 ** (-0.84), B / D, 1.5 ** 0.84))

    # ---- step 1: damped power iteration (floating point) ----
    y = np.arange(M, dtype=np.int64)
    live = (y % 3 != 0)
    is2 = (y % 3 == 2)
    i2 = (2 * y) % M
    x0 = np.where(is2, (2 * y - 1) // 3, 0)
    lifts = np.stack([(x0 + 2 * i * 3 ** (K - 1)) % M for i in range(3)])
    a, b = A / D, B / D

    def op(w):
        v = a * w[i2] + b * np.where(is2, w[lifts].min(axis=0), 0.0)
        return np.where(live, v, 0.0)

    w = np.where(live, 1.0, 0.0)
    it = 0
    while True:
        v = op(w)
        w = 0.5 * w + 0.5 * v / v.max()
        w /= w.max()
        it += 1
        if it % 250 == 0:
            r = op(w)[live] / w[live]
            gap = r.max() / r.min() - 1.0
            if gap < 2e-15 or it >= 20000:
                break
    r = op(w)[live] / w[live]
    print("power iteration: %d steps, CW bounds [%.13f, %.13f], gap %.1e"
          % (it, r.min(), r.max(), r.max() / r.min() - 1.0))
    print("  float exponent s0 + log2(rho) = %.8f" % (0.84 + math.log2(r.min())))
    print("  smallest/largest live entry (float) = %.6e" % (w[live].min() / w[live].max()))

    # ---- step 2: scale and round ----
    top = 2 ** BITS - 1
    wi = np.rint(w / w.max() * top).astype(np.int64)
    wi[~live] = 0
    assert wi[live].min() >= 1 and wi.max() == top
    table = [int(t) for t in wi]
    print("rounded table: max entry %d (= 2^%d - 1), min live entry %d"
          % (max(table), BITS, min(t for t in table if t > 0)))

    # ---- step 3: exact growth of the rounded table (python integers) ----
    best_num, best_den, best_y = None, None, None
    for yy in range(N):
        wy = table[yy % M]
        if wy == 0:
            continue
        rhs = A * table[(2 * yy) % M]
        if yy % 3 == 2:
            rhs += B * table[((2 * yy - 1) // 3) % M]
        # ratio rhs / (D * wy)
        if best_num is None or rhs * best_den < best_num * (D * wy):
            best_num, best_den, best_y = rhs, D * wy, yy
    R = (best_num * D) // best_den          # largest R with R * wy <= rhs for all y
    print("exact min over 0 <= y < 3^(k+1) of rhs/(D w_y) at y = %d: %.12f"
          % (best_y, best_num / best_den))
    print("largest admissible R (denominator D) = %d, i.e. rho >= %.6f" % (R, R / D))
    print("  float exponent from R: s0 + log2(R/D) = %.8f" % (0.84 + math.log2(R / D)))

    with open(out_path, "w", newline="\n") as fh:
        for yy, t in enumerate(table):
            fh.write("%d %d\n" % (yy, t))
    h = hashlib.sha256(open(out_path, "rb").read()).hexdigest()
    print("wrote %s  sha256 %s" % (out_path, h))
    print("elapsed %.1f s" % (time.time() - t0))


if __name__ == "__main__":
    main()
