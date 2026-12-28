# Writer's independent computation (round-2 revision) of the best exponent s_c(k)
# obtainable from weight tables modulo 3^k, k = 2..11.  Written from the definition
# in Section 12.6 / Appendix A of the report; not derived from any referee or audit code.
#
# Table inequality (growth rho), omega depending on y mod 3^k, omega_y = 0 iff 3 | y:
#   rho*omega_y <= 2^(-s) omega_{2y} + (3/2)^s [y = 2 mod 3] min_{lifts} omega_{(2y-1)/3}
# Operator A_s on positive vectors indexed by units mod 3^k.  For w > 0:
#   min_y (A w)_y / w_y  is a certified growth of the table w   (lower bound for rho_k(s)),
#   max_y (A w)_y / w_y  bounds the growth of every table       (upper bound for rho_k(s)),
# both valid because A_s is monotone and positively homogeneous.
# s_c(k) = sup{s : rho_k(s) >= 1}; we bracket it by bisection on the two bounds.
import sys, os
os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np

def build(k):
    M = 3**k; M1 = 3**(k-1)
    ys = np.array([y for y in range(M) if y % 3], dtype=np.int64)
    idx = -np.ones(M, dtype=np.int64); idx[ys] = np.arange(len(ys))
    dbl = idx[(2*ys) % M]                      # 2y is again a unit
    two = (ys % 3 == 2)
    b = ((2*ys[two] - 1)//3) % M1              # class of (2y-1)/3 mod 3^(k-1)
    lifts = np.stack([b + i*M1 for i in range(3)], axis=1)
    unit = (lifts % 3 != 0)                    # all three lifts have the same residue mod 3 (k>=2)
    lift_idx = np.where(unit, idx[lifts], -1)
    has = unit[:, 0]
    return ys, dbl, two, lift_idx, has

def apply(w, s, data):
    ys, dbl, two, lift_idx, has = data
    out = 2.0**(-s) * w[dbl]
    sec = np.zeros(two.sum())
    li = lift_idx[has]
    sec[has] = w[li].min(axis=1)
    out[two] += 1.5**s * sec
    return out

def bounds(s, data, w, iters=4000, tol=1e-15):
    lo = hi = None
    for it in range(iters):
        Aw = apply(w, s, data)
        r = Aw / w
        lo, hi = r.min(), r.max()
        if hi - lo < tol: break
        w = 0.5*(Aw/hi + w)                    # damped power iteration
        w /= w.max()
    return lo, hi, w

def s_crit(k, s_lo=0.3, s_hi=1.0, steps=40):
    data = build(k)
    w = np.ones(len(data[0]))
    for _ in range(steps):
        s = 0.5*(s_lo + s_hi)
        lo, hi, w = bounds(s, data, w)
        if lo >= 1.0: s_lo = s                 # explicit table with growth >= 1 at s
        elif hi < 1.0: s_hi = s                # no table with growth >= 1 at s
        else:                                  # undecided: refine iteration
            lo, hi, w = bounds(s, data, w, iters=40000)
            if lo >= 1.0: s_lo = s
            elif hi < 1.0: s_hi = s
            else: return s_lo, s_hi, 'undecided at %.12f (lo=%.3e hi=%.3e)' % (s, lo-1, hi-1)
    return s_lo, s_hi, ''

if __name__ == '__main__':
    gamma = {2:0.4365880,3:0.6112620,4:0.6891080,5:0.7335790,6:0.7608180,7:0.7825670,
             8:0.8031960,9:0.8168300,10:0.8295450,11:0.8417560}
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 11
    for k in range(2, kmax+1):
        a, b, note = s_crit(k)
        print(f"k={k:2d}  s_c in [{a:.9f}, {b:.9f}]  gamma_k={gamma[k]:.7f}  s_c-gamma ~ {0.5*(a+b)-gamma[k]:+.2e} {note}", flush=True)
