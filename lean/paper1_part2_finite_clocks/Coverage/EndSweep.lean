import Coverage.EndTotal
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem run_pairs (f : ℕ → ℝ) (N : ℕ) :
    runSum f (2*N)=runSum (fun n => f (2*n)+f (2*n+1)) N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,run_succ,run_succ,ih,run_succ,add_assoc]

theorem mass_pair (f : ℕ → ℝ) (k : ℕ) :
    massAt (pairAvg f) k ≤ massAt f (k+1) := by
  unfold massAt
  rw [pow_succ' (2:ℕ),run_pairs,pow_succ' (2:ℝ),div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold runSum
  rw [sum_div]
  apply sum_le_sum
  intro i _
  rw [pairAvg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

theorem end_sweep (f : ℕ → ℝ) (k j : ℕ) :
    massAt (sweep f j) k ≤ massAt f (j+k) := by
  induction j generalizing k with
  | zero => simp [sweep]
  | succ j ih =>
    rw [sweep,show j+1+k=j+(k+1) by omega]
    exact (mass_pair _ _).trans (ih _)

end
end Coverage.Shade
