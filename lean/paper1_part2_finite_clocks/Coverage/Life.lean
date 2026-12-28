import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace Coverage.Pay
noncomputable section
open Real

def lamp (v : ℝ) := (2*v-3)/9
def grow (v : ℝ) := 3073*(v+1)/2048
def life (v : ℝ) := if 6 ≤ v then 7+7*log (lamp v) else 0

theorem lamp_one {v : ℝ} (hv : 6 ≤ v) : 1 ≤ lamp v := by unfold lamp; linarith

theorem lamp_pos {v : ℝ} (hv : 6 ≤ v) : 0 < lamp v := zero_lt_one.trans_le (lamp_one hv)

theorem life_nn (v : ℝ) : 0 ≤ life v := by
  unfold life
  split
  · rename_i h;linarith [log_nonneg (lamp_one h)]
  · exact le_rfl

theorem log_one {x : ℝ} (hx : 0 < x) (h : x ≤ 2001/1000) : 7*log x ≤ 5 := by
  have h1 := log_le_log hx (h.trans (by norm_num : (2001:ℝ)/1000 ≤ (71/70)^50))
  rw [Real.log_pow] at h1
  norm_num at h1
  linarith only [h1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 71/70)]

theorem log_two {x : ℝ} (hx : 0 < x) (h : x ≤ 751/1000) : 7*log x ≤ -2 := by
  have h1 := log_le_log hx (h.trans (by norm_num : (751:ℝ)/1000 ≤ (349/350)^100))
  rw [Real.log_pow] at h1
  norm_num at h1
  linarith only [h1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 349/350)]

theorem life_step {v : ℝ} (hv : 6 ≤ v) :
    2 + life (v/2) + life (grow v) ≤ 2*life v := by
  have hg : 6 ≤ grow v := by unfold grow; linarith
  have hl := lamp_pos hv
  have hp := lamp_pos hg
  rw [life,life,life,ite_eq_left hv,ite_eq_left hg]
  by_cases hb : 6 ≤ v/2
  · rw [ite_eq_left hb]
    have he := lamp_pos hb
    have h : lamp (v/2)*lamp (grow v)/lamp v^2 ≤ 751/1000 := by
      rw [div_le_iff₀ (by positivity)]
      unfold lamp grow
      nlinarith [sq_nonneg (v-1)]
    have hn := log_two (by positivity) h
    rw [log_div (by positivity) (by positivity),log_mul he.ne' hp.ne',log_pow] at hn
    norm_num at hn; linarith only [hn]
  · rw [ite_eq_right hb]
    have h : lamp (grow v)/lamp v^2 ≤ 2001/1000 := by
      rw [div_le_iff₀ (by positivity)]
      unfold lamp grow
      nlinarith [sq_nonneg (v-6)]
    have hn := log_one (by positivity) h
    rw [log_div hp.ne' (by positivity),log_pow] at hn
    norm_num at hn; linarith only [hn]

/-- A tangent bound, valid for every choice of scale. -/
theorem life_upper {v : ℝ} (hv : 6 ≤ v) (i : ℕ) :
    life v ≤ 5*i + 7*lamp v/2^i := by
  rw [life,ite_eq_left hv]
  have h2 := log_one (by norm_num : (0:ℝ) < 2) (by norm_num)
  have hl := lamp_pos hv
  have h := log_le_sub_one_of_pos (show 0 < lamp v/2^i by positivity)
  rw [log_div hl.ne' (by positivity),log_pow] at h
  rw [mul_div_assoc]
  linarith only [h,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) i)]
end
end Coverage.Pay
