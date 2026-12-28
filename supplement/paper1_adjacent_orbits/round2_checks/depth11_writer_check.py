# Writer's own exact check (round 2) of the depth-11 certificate, written from the general
# statements of Appendix A (Lemmas A.1-A.4 for depth k); shares no code with the audit programs.
import sys, hashlib
from math import gcd
path = sys.argv[1]
raw = open(path, 'rb').read()
print("sha256", hashlib.sha256(raw).hexdigest())
k = 11; M = 3**k; D = 10**6; A = 558643; B = 1405777; R = 1000484; W = 2**32
lines = raw.decode('ascii').split('\n'); assert lines[-1] == '' and len(lines) == M + 1
w = []
for i, l in enumerate(lines[:-1]):
    a, b = l.split(' '); assert int(a) == i and str(int(a)) == a and str(int(b)) == b; w.append(int(b))
c1 = sum(1 for y in range(M) if (w[y] == 0) != (y % 3 == 0)); c2 = sum(1 for y in range(M) if not (0 <= w[y] < W))
c3 = (A**25 * 2**21 <= 10**150, B**25 * 2**21 <= 3**21 * 10**150, (A+1)**25 * 2**21 <= 10**150, (B+1)**25 * 2**21 <= 3**21 * 10**150)
viol = 0; best = None
for y in range(3**(k+1)):
    rhs = A * w[(2*y) % M] + (B * w[((2*y - 1)//3) % M] if y % 3 == 2 else 0)
    if R * w[y % M] > rhs: viol += 1
    if w[y % M] > 0:
        num, den = rhs, D * w[y % M]
        if best is None or num * best[1] < best[0] * den: best = (num, den, y)
g = gcd(best[0], best[1])
c5 = (R > D, R**5000 > 2**3 * D**5000, R**10000 > 2**7 * D**10000)
print(f"C1 viol {c1}; C2 viol {c2}; C3 {c3[:2]} (A+1,B+1 pass: {c3[2:]}); C4 viol {viol} over 0<=y<3^12")
print(f"min ratio rhs/(D w_y) = {best[0]//g}/{best[1]//g} = {best[0]/best[1]:.12f} at y={best[2]}")
print(f"C5: R>D {c5[0]}; (R/D)^5000>2^3 {c5[1]}; (R/D)^10000>2^7 {c5[2]} (expected False)")
