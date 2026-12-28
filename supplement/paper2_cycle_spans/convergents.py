#!/usr/bin/env python3
"""Independent check of the finite parts of Theorems 4.2 and 5.1 of paper2_cycle_spans.pdf.

Uses only the Python standard library.  log 2 and log 3 are computed with the
decimal module (correctly rounded natural logarithm) at 200 significant digits,
which is far more than needed for denominators below 10^28.

Checks:
  (a) min over 1<=q<=305, p of |p log2 - q log3| is attained at 84/53, and
      1000*|Lambda| >= 1 there (Lemma 2.1); likewise the minimum for q <= 8191
      (1054/665).
  (b) every convergent p/q of log_2 3 with p/q > log_2 3 and 306 <= q < 2^25
      has q^3*Lambda > 80, and every such convergent with 2^25 <= q <= 10^27
      has q^5*Lambda > 320  (finite part of the proof of
      Theorem 4.2, via Legendre's criterion).
  (c) the convergents p/q > log_2 3 with 306 <= q <= 10^27 satisfying both
      4*q*Lambda < 1 and q^2*Lambda < 7.2e7 are exactly the three exceptional
      pairs in the proof of Theorem 5.1.
  (d) for the three exceptional pairs, 0 < 2*q*P < 3*Lambda, where
      P = eta^i + eta^j - eta^m - eta^n and eta = 2^(1/q).
Usage: python3 -I convergents.py
"""
from decimal import Decimal, getcontext

getcontext().prec = 200
L2 = Decimal(2).ln()
L3 = Decimal(3).ln()
ALPHA = L3 / L2


def lam(p, q):
    return p * L2 - q * L3


def convergents(limit):
    a, x = [], ALPHA
    h0, h1, k0, k1 = 0, 1, 1, 0
    out = []
    while True:
        ai = int(x)
        a.append(ai)
        h0, h1 = h1, ai * h1 + h0
        k0, k1 = k1, ai * k1 + k0
        out.append((h1, k1))
        if k1 > limit:
            return out
        x = 1 / (x - ai)


def main():
    conv = convergents(10**28)
    print("convergents up to q > 10^28:", len(conv))
    # (a)
    for k, C in ((305, 1000), (8191, 32000)):
        best = min((c for c in conv if 1 <= c[1] <= k), key=lambda c: abs(lam(*c)))
        # largest convergent denominator <= k gives the minimum (best approximation)
        cand = max((c for c in conv if 1 <= c[1] <= k), key=lambda c: c[1])
        v = C * abs(lam(*cand))
        print(f"(a) k={k}: minimiser {cand[0]}/{cand[1]}, C*|Lambda| = {v:.6f}", "OK" if v >= 1 and cand == best else "FAIL")
    # (b)
    ok = True
    worst3 = worst5 = None
    for p, q in conv:
        L = lam(p, q)
        if L <= 0 or q < 306 or q > 10**27:
            continue
        if q < 2**25:
            v = q**3 * L
            worst3 = v if worst3 is None or v < worst3 else worst3
            ok &= v > 80
        else:
            v = q**5 * L
            worst5 = v if worst5 is None or v < worst5 else worst5
            ok &= v > 320
    print(f"(b) min q^3*Lambda on [306,2^25): {worst3:.4e}; min q^5*Lambda on [2^25,10^27]: {worst5:.4e}", "OK" if ok else "FAIL")
    # (c)
    hits = []
    for p, q in conv:
        L = lam(p, q)
        if L > 0 and 306 <= q <= 10**27 and 4 * q * L < 1 and q * q * L < Decimal("7.2e7"):
            hits.append((p, q))
    expected = [(301994, 190537), (17087915, 10781274), (630138897, 397573379)]
    print("(c) upper convergents with 4qL<1 and q^2 L<7.2e7:", hits, "OK" if hits == expected else "FAIL")
    viol = [(p, q) for p, q in conv if lam(p, q) > 0 and 306 <= q <= 6 * 10**9 and not 4 * q * lam(p, q) < 1]
    print("    upper convergents with 306<=q<=6e9 violating 4qL<1:", viol)
    # (d)
    cols = {(301994, 190537): (0, 3574, 342, 3236),
            (17087915, 10781274): (0, 18552, 3002, 15553),
            (630138897, 397573379): (20978, 136728, 0, 157701)}
    for (p, q), (i, j, m, n) in cols.items():
        eta = (L2 / q).exp()
        P = eta**i + eta**j - eta**m - eta**n
        L = lam(p, q)
        lim = 50 * max(i, j, m, n) < q
        margin = (3 * L - 2 * q * P) / (3 * L)
        good = P > 0 and 2 * q * P < 3 * L and lim
        print(f"(d) (p,q)=({p},{q}) cols={i,j,m,n}: q^2P={q*q*P:.7f} 3qL/2={3*q*L/2:.6f} margin={100*margin:.1f}%", "OK" if good else "FAIL")


if __name__ == "__main__":
    main()
