import Coverage.EndLift
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

def fullMean (f : ℕ → ℝ) (N : ℕ) : ℝ := runSum (fun i => |f i|) N/N

theorem full_nn (f : ℕ → ℝ) (N : ℕ) : 0≤fullMean f N :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)

theorem end_every (h : Fades f) : Tendsto (fullMean f) atTop (𝓝 0) := by
  unfold Fades at h
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (full_nn f n),?_⟩
  intro ε hε
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h.eventually_lt_const (half_pos hε))
  apply eventually_atTop.mpr
  refine ⟨2^K,fun n hn => ?_⟩
  let k := Nat.log 2 n
  have hp : 0<n := lt_of_lt_of_le (by positivity) hn
  have hk : K≤k := Nat.le_log_of_pow_le (by decide) hn
  have hu : n<2^(k+1) := Nat.lt_pow_succ_log_self (by decide) n
  have hv : (2:ℝ)^k≤n := by exact_mod_cast Nat.pow_log_le_self 2 hp.ne'
  have he := (div_lt_iff₀ (show (0:ℝ)<2^(k+1) by positivity)).mp
    (hK (k+1) (by omega))
  unfold fullMean
  apply (div_lt_iff₀ (by exact_mod_cast hp)).mpr
  apply lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg (range_mono hu.le)
    (fun i _ _ => abs_nonneg (f i)))
  refine he.trans_le ?_
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_left hv hε.le]

end
end Coverage.Shade
