import Coverage.Scale
namespace Coverage.Sep
open Real Nat

theorem bridge_cost {u v j : ℕ} (h :
    1 ≤ (lcmUpto (5*j+1):ℝ)*(v*(1/576)^j+5529600^j*|delta u v|))
    (hL : lcmUpto (5*j+1) ≤ 432^j) (hs : 2*(v:ℝ) ≤ (4/3)^j) :
    1 ≤ 2*Q^j*|delta u v| := by
  have he := h.trans (mul_le_mul_of_nonneg_right
    (show (lcmUpto (5*j+1):ℝ) ≤ 432^j by exact_mod_cast hL) (by positivity))
  rw [Q,mul_pow]
  linarith only [he,scale_small hs]

theorem not_close {u v : ℕ} (hv : 0 < v) (h : u ≤ v ∨ 2*v ≤ u) :
    (1:ℝ)/4 ≤ |delta u v| := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
  rcases h with h|h
  · have ha := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2/3)
    rw [Real.log_div (by norm_num) (by norm_num)] at ha
    have hb := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) v)
    apply le_trans _ (neg_le_abs _)
    unfold delta
    linarith only [hv',hb,mul_le_mul_of_nonneg_right
      (show (u:ℝ) ≤ v by exact_mod_cast h) h2.le]
  · have ha := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/4)
    rw [Real.log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,Real.log_pow] at ha
    norm_num at ha
    have hb := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) v)
    apply le_trans _ (le_abs_self _)
    unfold delta
    linarith only [hv',hb,mul_le_mul_of_nonneg_right
      (show 2*(v:ℝ) ≤ u by exact_mod_cast h) h2.le]

theorem measure_of (D : type_of% @dense) (L : type_of% @both) :
    ∀ {u v : ℕ}, 0 < v → 1 ≤ (4*(v:ℝ))^80*|delta u v| := by
  intro u v hv
  by_cases ho : u ≤ v ∨ 2*v ≤ u
  · have he : (4:ℝ) ≤ (4*v)^80 := by
      have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
      have h1 : (4:ℝ) ≤ 4*v := by linarith
      exact h1.trans ((pow_one _).symm.le.trans
        (pow_le_pow_right₀ (by linarith) (by decide : 1 ≤ 80)))
    exact (show (1:ℝ) ≤ 4*(1/4) by norm_num).trans
      (mul_le_mul he (not_close hv ho) (by norm_num) (by positivity))
  obtain ⟨n,h1,h2⟩ := scale_for hv
  obtain ⟨j,hj,hn,hg,_,hl⟩ := D n
  have h3 := h1.trans (pow_le_pow_right₀ (by norm_num) hn)
  have h4 := bridge_cost (u:=u) (L hj (by omega) (by omega)) hl h3
  exact h4.trans (mul_le_mul_of_nonneg_right (scale_cost hg h2) (abs_nonneg _))

/-- An elementary effective lower bound for the linear form in both signs. -/
theorem measure {u v : ℕ} (hv : 0 < v) : 1 ≤ (4*(v:ℝ))^80*|delta u v| :=
  measure_of dense both hv

end Coverage.Sep
