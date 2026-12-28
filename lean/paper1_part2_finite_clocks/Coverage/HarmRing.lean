import Coverage.EndTotal
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem harm_ring (f : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ range (2^k), charge 1 f (2^k+i)) ≤ massAt f (k+1)*2 := by
  unfold massAt runSum
  rw [pow_succ (2:ℝ),div_mul_eq_div_div,div_mul_cancel₀ _ (by norm_num : (2:ℝ)≠0),
    two_next,sum_range_add,add_div,sum_div,sum_div]
  apply le_add_of_nonneg_of_le
  · exact sum_nonneg (fun i _ => div_nonneg (abs_nonneg _) (by positivity))
  apply sum_le_sum
  intro i _
  rw [charge_one]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) i]

end
end Coverage.Shade
