import Coverage.ShadeKill
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

def margin : ℝ := 1/1000
def high : ℝ := corePower+margin

theorem high_value : high=(801:ℝ)/1000 := by norm_num [high,corePower,margin]
theorem high_pos : 0<high := by rw [high_value];norm_num
theorem high_lt : high<1 := by rw [high_value];norm_num
theorem margin_pos : 0<margin := by norm_num [margin]

set_option maxRecDepth 6000 in
theorem margin_gain : (2:ℝ)^margin<growth := by
  have hp := zero_lt_one.trans growth_gt
  apply (pow_lt_pow_iff_left₀ (by positivity) hp.le (by decide : (1000:ℕ)≠0)).mp
  rw [←Real.rpow_mul_natCast (by norm_num),show margin*((1000:ℕ):ℝ)=1 by norm_num [margin],
    Real.rpow_one, show (1000:ℕ)=100*10 by decide,pow_mul]
  have hl : (2:ℝ)<((109:ℝ)/100)^10 := by norm_num
  have hr : (109:ℝ)/100≤growth^100 := by norm_num [growth]
  exact hl.trans_le (pow_le_pow_left₀ (by norm_num) hr 10)

theorem higher_cost (f : ℕ → ℝ) (n : ℕ) :
    charge corePower f n=((n:ℝ)+1)^margin*charge high f n := by
  unfold charge high toll
  rw [Real.rpow_add (by positivity)]
  field_simp

theorem shade_excess :
    (2:ℝ)^margin<growth ∧ ∀ {f : ℕ → ℝ}, Light high f → ∀ N : ℕ,
      runSum (stake f) N ≤ (N:ℝ)^margin*(1048576*total high f) := by
  refine ⟨margin_gain,?_⟩
  intro f hl N
  have hb (n : ℕ) (hn : n∈range N) : stake f n ≤
      ((N:ℝ)^margin*1048576)*charge high f n := by
    have he : (n:ℝ)+1≤N := by exact_mod_cast mem_range.mp hn
    unfold stake
    rw [higher_cost,←mul_assoc,mul_comm (credit n:ℝ)]
    apply mul_le_mul_of_nonneg_right _ (charge_nn _ _ _)
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) he margin_pos.le)
      (by exact_mod_cast (credit_small n).le) (by positivity) (by positivity)
  unfold Light at hl
  apply (sum_le_sum hb).trans
  rw [←mul_sum,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (hl.sum_le_tsum (range N) (fun n _ => charge_nn _ _ _))
    (by positivity)

end
end Coverage.Shade
