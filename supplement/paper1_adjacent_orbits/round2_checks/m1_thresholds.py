# Writer's independent checks for the round-2 revision (issue M1); exact integer arithmetic
# unless stated.  Written from the statements in Part II of the report, not from referee code.
#
# (A) Lemma 15.25 below 8192: for 29 <= k <= KMAX and every admissible (m,r) with m >= 1
#     (r >= 1, m <= r, 192 m r^2 <= k), check 16*64^m*(3k+1)*Gamma_{k+l}*2^l*2^k <= 3^k, l = m r,
#     with the report's constants Gamma_t = 90 (t<46), 32000 (46<=t<8192), (4t)^80 (t>=8192).
#     For m = 0 the inequality is Lemma 15.12 (auxA); also checked for 29 <= k <= KMAX.
# (B) Criterion of Remark 14.5 for 29 <= k <= 8191, given Theorem H for all k >= 29:
#     exists admissible (m,r) (r>=1, 0<=m<=r, 192 m r^2 <= k) with q(k)-k <= m r and
#     64^m (3k+1) <= 4 k^2, where q(k) = k + floor(sqrt(k*floor(log2 k))/40).
# (C) Ellison-type constant: for u in S = {1..11,13,14,16,19,27} and z >= 1 with
#     |z log 3 - u log 2| < 1/2, the minimum of |z log 3 - u log 2| (60-digit decimal).
#     Then a sanity check that max(74, 2 e^{z/5}) * |delta(u,z)| >= 1 for 1 <= z <= ZMAX and the
#     nearest u (hence all u).
import sys
from math import isqrt
from decimal import Decimal, getcontext

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
ZMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 3000

def Gamma(t):
    if t < 46: return 90
    if t < 8192: return 32000
    return (4*t)**80

# (A)
fails = []; checked = 0; worst = None
pow3 = 3**29; pow2 = 2**29
for k in range(29, KMAX+1):
    if k > 29: pow3 *= 3; pow2 *= 2
    # m = 0 (Lemma 15.12)
    if not (16*(3*k+1)*Gamma(k)*pow2 <= pow3): fails.append((k, 0, 0))
    checked += 1
    m = 1
    while 192*m**3 <= k:                     # m <= r and 192 m r^2 <= k force 192 m^3 <= k
        rmax = isqrt(k // (192*m))
        while 192*m*rmax*rmax > k: rmax -= 1
        for r in range(m, rmax+1):
            l = m*r
            lhs = 16 * 64**m * (3*k+1) * Gamma(k+l) * 2**l * pow2
            checked += 1
            if lhs > pow3: fails.append((k, m, r))
            else:
                # margin in bits: log2(3^k / lhs)
                mb = pow3.bit_length() - lhs.bit_length()
                if worst is None or mb < worst[0]: worst = (mb, k, m, r)
        m += 1
print(f"(A) Lemma 15.25 / 15.12 with the report's Gamma for 29<=k<={KMAX}: {checked} cases, {len(fails)} failures",
      fails[:10])
print(f"    smallest margin (bit-length difference, m>=1): {worst}")

# (B)
def q(k):
    j = k.bit_length() - 1
    return k + isqrt(k*j)//40
bad = []
for k in range(29, 8192):
    need = q(k) - k
    ok = False
    m = 0
    while True:
        # admissible (m,r): r >= max(1,m), 192 m r^2 <= k
        rmin = max(1, m)
        if 192*m*rmin*rmin > k: break
        if 64**m*(3*k+1) <= 4*k*k:
            if m == 0:
                ok = (need == 0)
            else:
                rmax = isqrt(k // (192*m))
                while 192*m*rmax*rmax > k: rmax -= 1
                if rmax >= rmin and m*rmax >= need: ok = True
        if ok: break
        m += 1
    if not ok: bad.append(k)
def ranges(xs):
    out = []; 
    for x in xs:
        if out and x == out[-1][1] + 1: out[-1][1] = x
        else: out.append([x, x])
    return out
print(f"(B) Remark 14.5 criterion, 29<=k<=8191: {len(bad)} failures; failure ranges {ranges(bad)[:12]}{' ...' if len(ranges(bad))>12 else ''}")
print(f"    min failure {min(bad) if bad else None}, max failure {max(bad) if bad else None}")
holds = [k for k in range(29, 8192) if k not in set(bad)]
print(f"    holding ranges: {ranges(holds)[:6]} ... last {ranges(holds)[-1]}")

# (C)
getcontext().prec = 60
L2 = Decimal(2).ln(); L3 = Decimal(3).ln()
S = [1,2,3,4,5,6,7,8,9,10,11,13,14,16,19,27]
best = None
for u in S:
    for z in range(1, 40):
        d = abs(z*L3 - u*L2)
        if d < Decimal('0.5') and (best is None or d < best[0]): best = (d, u, z)
print(f"(C) min |z log3 - u log2| over u in S, |.|<1/2: {best[0]:.8f} at (u,z)=({best[1]},{best[2]}); 1/74 = {Decimal(1)/74:.8f}; 74*min = {74*best[0]:.6f}")
worst = None
for z in range(1, ZMAX+1):
    ustar = int((z*L3/L2).to_integral_value())
    for u in (ustar-1, ustar, ustar+1):
        if u < 1: continue
        d = abs(z*L3 - u*L2)
        G = max(Decimal(74), 2*(Decimal(z)/5).exp())
        val = G*d
        if worst is None or val < worst[0]: worst = (val, u, z)
print(f"    min over 1<=z<={ZMAX} of max(74,2e^(z/5))*|delta|: {worst[0]:.6f} at (u,z)=({worst[1]},{worst[2]})  (>= 1 required)")
