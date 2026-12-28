import Coverage.AffineWide
import Coverage.AheadLower
import Coverage.SpanLower
import Coverage.SpanSparse
import Coverage.SpanCount
import Coverage.SpanHarm
import Coverage.SpanNecessary
/-!
# Paper 1B: unmet counts of affine pairs under finite clocks

Wrapper added by the T274 audit (2026-12-28). It adds no declarations. Namespace `Coverage.Shade`;
`hits (late d x p t) k` is `L_k(t) = #{0 ≤ n < 2^k : ¬∃ i j ≤ t, T^i(dn+x) = T^j(d(n+p)+x)}`.
* `affine_wide`  : `0<d → 0<p → 29≤k → 3^k*p≤4^k → (2^k)^2 ≤ 4*(3k+1)*(hits (late d x p k) k)^2`
* `ahead_lower`  : the same with clock `k+m*r` and factor `64^m`, for `8192≤k`, `0<r`, `m≤r`, `192*m*r^2≤k`
* `span_lower`   : clock `spanFixed A k = k + A*⌊√k⌋`, for `3p≤k`, `192*(spanBase A)^3≤k`
* `span_count`   : `2^24≤k → 3^k*p≤4^k → 2^k ≤ 4*k*hits (late d x p (spanLog k)) k`
* `span_sparse`, `span_harm`, `span_necessary` : necessary conditions on a clock table `c` with
  `Summable (fun k => ratio (late d x p (c k)) k)` (`Passes d x p c`).
The open condition `ClockBudget` (some `d x p > 0` and some table `c` pass) is only defined, not assumed.
-/
#print axioms Coverage.Shade.affine_wide
#print axioms Coverage.Shade.ahead_lower
#print axioms Coverage.Shade.span_lower
#print axioms Coverage.Shade.span_sparse
#print axioms Coverage.Shade.span_count
#print axioms Coverage.Shade.span_harm
#print axioms Coverage.Shade.span_necessary
