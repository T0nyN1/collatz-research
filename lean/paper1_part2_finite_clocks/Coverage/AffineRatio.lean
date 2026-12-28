import Coverage.AffineSlope
import Mathlib.Analysis.Complex.ExponentialBounds
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t u v r s C H M Q : ℕ}
open Real

theorem bounded_ratio {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (h : (H:ℝ)*a≤((H:ℝ)+1)*b) : (H:ℝ)*(log a-log b)≤1 := by
  rw [←log_div ha.ne' hb.ne']
  apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity))
    (by positivity : (0:ℝ)≤H)).trans
  field_simp
  linarith only [h]

theorem affine_ratio (hu : H*2^M≤(H+1)*3^Q) (hl : H*3^Q≤(H+1)*2^M) :
    (H:ℝ)*|Sep.delta M Q|≤1 := by
  have h1 : (H:ℝ)*2^M≤((H:ℝ)+1)*3^Q := by exact_mod_cast hu
  have h2 : (H:ℝ)*3^Q≤((H:ℝ)+1)*2^M := by exact_mod_cast hl
  have h3 := bounded_ratio (by positivity) (by positivity) h1
  have h4 := bounded_ratio (by positivity) (by positivity) h2
  rw [log_pow,log_pow] at h3 h4
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) H),←abs_mul,abs_le]
  unfold Sep.delta
  constructor <;> linarith only [h3,h4]

end
end Coverage.Shade
