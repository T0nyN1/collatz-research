import Coverage.AffineDet
import Coverage.StrictGain
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Real Shade

set_option exponentiation.threshold 2000 in
theorem arc_floor_of (D : type_of% @affine_det) {p q : ℕ} (hq : 0 < q) (hl : 0 < Sep.delta p q)
    (hu : 589824*Sep.delta p q ≤ q) :
    306 ≤ q ∧ 1584*q < 1000*p ∧ 1000*p < 1586*q := by
  have hh : 306 ≤ q := by
    by_contra! he
    have hm : FarSlope 305 1000 := D (Q:=306) (M:=485) (H:=970)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hs := hm p q hq (by omega)
    rw [abs_of_pos hl] at hs
    norm_num at hs
    linarith only [hu,hs,show (q:ℝ) ≤ 305 by exact_mod_cast (show q ≤ 305 by omega)]
  have hq' : (0:ℝ) < q := by positivity
  have hp' : (0:ℝ) ≤ p := by positivity
  have h₁ := mul_le_mul_of_nonneg_left log_two_gt_d9.le hp'
  have h₂ := mul_le_mul_of_nonneg_left log_two_lt_d9.le hp'
  have h₃ := mul_le_mul_of_nonneg_left log_three_gt_d9.le hq'.le
  have h₄ := mul_le_mul_of_nonneg_left log_three_lt_d9.le hq'.le
  unfold Sep.delta at hl hu
  have hm : (1584:ℝ)*q < 1000*p ∧ (1000:ℝ)*p < 1586*q := by
    constructor <;> linarith only [h₁,h₂,h₃,h₄,hq',hl,hu]
  exact ⟨hh,by exact_mod_cast hm⟩

theorem arc_floor {p q : ℕ} (hq : 0 < q) (hl : 0 < Sep.delta p q)
    (hu : 589824*Sep.delta p q ≤ q) :
    306 ≤ q ∧ 1584*q < 1000*p ∧ 1000*p < 1586*q :=
  arc_floor_of affine_det hq hl hu
end
end Coverage.Direct
