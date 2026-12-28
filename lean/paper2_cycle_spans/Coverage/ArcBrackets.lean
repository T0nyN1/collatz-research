import Coverage.AffineDet
import Coverage.StrictGain
import Coverage.MarkFare
-- T289 (audit copy): import block pruned; removed: 
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Real Finset

def arcNear (p q : ℕ) (z : ℤ) : Prop :=
  (z:ℝ) ≤ 10^62 * Sep.delta p q ∧ 10^62 * Sep.delta p q ≤ (z:ℝ)+1

set_option maxRecDepth 4000 in
theorem arc_bracket {p q : ℕ} {z : ℤ} {x : ℝ}
    (he : x=1-2^p/3^q) (hx : |x| < 1)
    (h : 10^62 * (|(∑ i ∈ range 25, x^(i+1)/(i+1)) + ((z:ℝ)+1/2)/10^62| +
         |x|^26/(1-|x|)) ≤ 1/2) :
    arcNear p q z := by
  have hm := Real.abs_log_sub_add_sum_range_le hx 25
  have hl : log (1-x) = Sep.delta p q := by
    rw [he,sub_sub_cancel,log_div (by positivity) (by positivity),log_pow,log_pow,Sep.delta]
  rw [hl] at hm
  have ht := add_le_add (le_abs_self ((∑ i ∈ range 25, x^(i+1)/(i+1)) +
    ((z:ℝ)+1/2)/10^62)) ((neg_le_abs _).trans hm)
  have hu := add_le_add (neg_le_abs ((∑ i ∈ range 25, x^(i+1)/(i+1)) +
    ((z:ℝ)+1/2)/10^62)) ((le_abs_self _).trans hm)
  unfold arcNear
  constructor <;> linarith only [ht,hu,h]

set_option exponentiation.threshold 20000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
theorem arc_brackets :
    arcNear 84 53 (-208813237440765290049935440703062797498827834427959580167889) ∧
    arcNear 485 306 102223913190950041253640892276989448545447096246601771333851 := by
  constructor
  · apply arc_bracket rfl (by norm_num)
    norm_num [sum_range_succ]
  · apply arc_bracket rfl (by norm_num)
    norm_num [sum_range_succ]
end
end Coverage.Direct
