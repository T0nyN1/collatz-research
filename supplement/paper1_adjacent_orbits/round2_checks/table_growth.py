# Sanity check (writer, round 2): growth of the supplement's depth-8 table under the operator of
# table_optimum.py at s = 4/5 with exact coefficients 2^(-4/5), (3/2)^(4/5) (floating point).
import sys
sys.path.insert(0, '.')
import numpy as np
from table_optimum import build, apply
k = 8; M = 3**k
om = {}
for line in open(sys.argv[1]):
    y, w = line.split(); om[int(y)] = int(w)
data = build(k); ys = data[0]
w = np.array([om[int(y)] for y in ys], dtype=float)
r = apply(w, 0.8, data) / w
print("min growth at s=4/5: %.7f ; implied exponent 4/5+log2(min) = %.6f" % (r.min(), 0.8+np.log2(r.min())))
