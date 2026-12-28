import Coverage.LogForm
import Coverage.Slope
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Topology.Algebra.InfiniteSum.Real
-- T289 (audit copy): import block pruned; removed: Coverage.AffineFare
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t u v r s C H M Q : ℕ}
open Real

def FarSlope (k C : ℕ) := ∀ u v : ℕ, 0<v → v≤k → 1 ≤ (C:ℝ)*|Sep.delta u v|

theorem affine_order (hc : 4≤C) (hf : FarSlope k C) (hi : s≤t) (hj : u≤k)
    (he : (C:ℝ)*|Sep.delta t u-Sep.delta s v| < 1) : t=s ∧ u=v := by
  by_cases hv : u≤v
  · have hx := mul_le_mul_of_nonneg_right (show (4:ℝ)≤C by exact_mod_cast hc)
      (abs_nonneg (Sep.delta t u-Sep.delta s v))
    apply Pay.order_clocks hi hv
    linarith only [he,hx,le_abs_self (Sep.delta t u-Sep.delta s v)]
  have hd : Sep.delta t u-Sep.delta s v=Sep.delta (t-s) (u-v) := by
    unfold Sep.delta
    rw [Nat.cast_sub hi,Nat.cast_sub (by omega : v≤u)]
    ring
  rw [hd] at he
  exact (he.not_ge (hf _ _ (by omega) (by omega))).elim

theorem affine_slope (hc : 4≤C) (hf : FarSlope k C) (hu : u≤k) (hv : v≤k)
    (he : ¬(t=s ∧ u=v)) : 1 ≤ (C:ℝ)*|Sep.delta t u-Sep.delta s v| := by
  by_contra! h
  rcases le_total s t with h'|h'
  · exact he (affine_order hc hf h' hu h)
  rw [abs_sub_comm] at h
  obtain ⟨hs,hv⟩ := affine_order hc hf h' hv h
  exact he ⟨hs.symm,hv.symm⟩

end
end Coverage.Shade
