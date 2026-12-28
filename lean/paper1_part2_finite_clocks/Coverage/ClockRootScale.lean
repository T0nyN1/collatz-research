import Mathlib.Analysis.PSeries
import Coverage.ApClock
import Coverage.HarmCount
import Coverage.ShadeMany
import Coverage.ShadeRing
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.ZMod.UnitsCyclic
-- T307 (public copy): import block pruned; removed: Coverage.ClockLower
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}
variable {c cap : ℕ → ℕ}

def shortCharge (c cap : ℕ → ℕ) (k : ℕ) :=
  if c k≤cap k then 1/Real.sqrt ((k:ℝ)+1) else 0

def Passes (d x p : ℕ) (c : ℕ → ℕ) :=
  Summable (fun k => ratio (late d x p (c k)) k)

theorem clock_root_scale {P : ℕ → Prop} (h : (2^k)^2 ≤ m^2*(3*k+1)*(hits P k)^2) :
    1/Real.sqrt ((k:ℝ)+1) ≤ 2*m*ratio P k := by
  have hr : ((2:ℝ)^k)^2≤(m:ℝ)^2*(3*k+1)*(hits P k:ℝ)^2 := by exact_mod_cast h
  have hm : (0:ℝ) ≤ m := by positivity
  unfold ratio
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow _ (Real.sqrt _),Real.sq_sqrt (by positivity)]
  apply hr.trans
  calc
    _ ≤ (m:ℝ)^2*(4*(k+1))*(hits P k:ℝ)^2 := by
      gcongr
      linarith [Nat.cast_nonneg (α:=ℝ) k]
    _ = _ := by ring

theorem short_charge_nn (c cap : ℕ → ℕ) (k : ℕ) : 0≤shortCharge c cap k := by
  unfold shortCharge
  split <;> positivity

theorem sparse_table (hc : Passes d x p c)
    (h : ∀ k, n≤k → (2^k)^2≤m^2*(3*k+1)*(hits (late d x p (cap k)) k)^2) :
    Summable (shortCharge c cap) := by
  unfold Passes at hc
  apply (summable_nat_add_iff n).mp
  refine Summable.of_nonneg_of_le (fun _ => short_charge_nn _ _ _) ?_
    (((summable_nat_add_iff n).mpr hc).mul_left (2*m:ℝ))
  intro l
  let k := l+n
  change shortCharge c cap k ≤ 2*m*ratio (late d x p (c k)) k
  unfold shortCharge
  split
  next he =>
    apply (clock_root_scale (h k (Nat.le_add_left _ _))).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (hits_bound _ _ (fun _ => late_mono he) k)) (by positivity)
  exact mul_nonneg (by positivity) (ratio_nn _ _)

end
end Coverage.Shade
