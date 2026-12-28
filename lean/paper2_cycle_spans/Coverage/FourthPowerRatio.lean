import Coverage.FourthPowerEscape
namespace Coverage.CoprimeAttack.Fourth
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
open Coverage.Direct Real

theorem power_ratio {p q : ℕ} (hq : 0<q) (hl : 0<Sep.delta p q)
    (hw : (5*Sep.delta p q)^25*(q:ℝ)^31 < 1) :
    0 < (p:ℝ)/q-log 3/log 2 ∧
    3*((p:ℝ)/q-log 3/log 2) < (q:ℝ)^(-(56/25:ℝ)) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  have h₂ : 0 < log 2 := by linarith only [log_two_gt_d9]
  have hd : (p:ℝ)/q-log 3/log 2 = Sep.delta p q/(q*log 2) := by
    unfold Sep.delta
    field_simp
  rw [hd]
  have hu : 3*(Sep.delta p q/(q*log 2))*q ≤ 5*Sep.delta p q := by
    rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have ht : 3 ≤ 5*log 2 := by linarith only [log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ Sep.delta p q*q)]
  refine ⟨by positivity,?_⟩
  have hf : (3*(Sep.delta p q/(q*log 2)))^25*(q:ℝ)^56 < 1 := by
    calc
      _ = (3*(Sep.delta p q/(q*log 2))*q)^25*(q:ℝ)^31 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 25)
        (by positivity)
      _ < _ := hw
  have he : ((q:ℝ)^(-(56/25:ℝ)))^25 = ((q:ℝ)^56)⁻¹ := by
    rw [←Real.rpow_mul_natCast hp.le,
      show -(56/25:ℝ)*↑(25:ℕ)=-(↑(56:ℕ):ℝ) by norm_num,
      Real.rpow_neg hp.le,Real.rpow_natCast]
  by_contra! hn
  have hh := pow_le_pow_left₀ (show 0 ≤ (q:ℝ)^(-(56/25:ℝ)) by positivity) hn 25
  rw [he] at hh
  exact hf.not_ge (by
    convert mul_le_mul_of_nonneg_right hh (show 0≤(q:ℝ)^56 by positivity) using 1
    rw [inv_mul_cancel₀ (by positivity)])

theorem fourth_ratio_of (Arg0 : type_of% @arc_turn) (Arg1 : type_of% @power_ratio) (Arg2 : type_of% @power_loop) {x p q : ℕ} (hx : LeastBad x) (hb : FourthBound x) (l : ArcLoop x p q) :
    0 < (p:ℝ)/q-log 3/log 2 ∧
    3*((p:ℝ)/q-log 3/log 2) < (q:ℝ)^(-(56/25:ℝ)) := by
  obtain ⟨hq,_,_,hl,_⟩ := Arg0 l.bad l.pos l.back l.count
  exact Arg1 (by omega) hl (Arg2 hx hb l).2

theorem fourth_ratio {x p q : ℕ} (hx : LeastBad x) (hb : FourthBound x) (l : ArcLoop x p q) :
    0 < (p:ℝ)/q-log 3/log 2 ∧
    3*((p:ℝ)/q-log 3/log 2) < (q:ℝ)^(-(56/25:ℝ)) :=
  fourth_ratio_of arc_turn power_ratio power_loop hx hb l

end Coverage.CoprimeAttack.Fourth

