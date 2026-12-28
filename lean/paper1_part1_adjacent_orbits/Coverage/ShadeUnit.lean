import Coverage.TintRoot
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

def toll (s : ℝ) (n : ℕ) := ((n:ℝ)+1)^s
def charge (s : ℝ) (f : ℕ → ℝ) (n : ℕ) := |f n|/toll s n
def Light (s : ℝ) (f : ℕ → ℝ) := Summable (charge s f)
def total (s : ℝ) (f : ℕ → ℝ) := ∑' n, charge s f n

theorem toll_pos (s : ℝ) (n : ℕ) : 0<toll s n := by unfold toll;positivity

theorem charge_nn (s : ℝ) (f : ℕ → ℝ) (n : ℕ) : 0≤charge s f n :=
  div_nonneg (abs_nonneg _) (toll_pos s n).le

theorem shade_unit (hs : 0≤s) {b r : ℕ} (hr : r<b) (x : ℝ) (n : ℕ) :
    |x|/toll s n ≤ (b:ℝ)^s*(|x|/toll s (b*n+r)) := by
  have hb : (r:ℝ)+1≤b := by exact_mod_cast hr
  have he : toll s (b*n+r)≤(b:ℝ)^s*toll s n := by
    unfold toll
    rw [←Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hs
    push_cast
    linarith
  rw [←mul_div_assoc,div_le_div_iff₀ (toll_pos _ _) (toll_pos _ _)]
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (by ring)

end
end Coverage.Shade
