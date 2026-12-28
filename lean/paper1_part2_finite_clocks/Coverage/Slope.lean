import Coverage.Slack
namespace Coverage.Pay
open Real

def Later (B t k s h : ℕ) :=
  h < k ∧ k-h < t-s ∧ t-s < 2*(k-h) ∧ 2^B ≤ 44*(4*(k-h))^80

theorem log_bounds : (1:ℝ)/2 ≤ log 2 ∧ (1:ℝ)/2 ≤ log 3 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [log_inv] at h
  constructor
  · linarith only [h]
  linarith only [h,log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 3)]

theorem small_delta {B : ℕ} (hb : 8 ≤ B) : (44:ℝ)/2^B < 1/4 := by
  rw [div_lt_iff₀ (by positivity)]
  linarith only [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb]

theorem order_clocks {t k s h : ℕ} (ht : s ≤ t) (hk : k ≤ h)
    (he : Sep.delta t k - Sep.delta s h < 1/4) : t=s ∧ k=h := by
  have h1 := mul_le_mul_of_nonneg_left log_bounds.1
    (sub_nonneg.mpr (show (s:ℝ) ≤ t by exact_mod_cast ht))
  have h2 := mul_le_mul_of_nonneg_left log_bounds.2
    (sub_nonneg.mpr (show (k:ℝ) ≤ h by exact_mod_cast hk))
  have h3 : t+k ≤ s+k := by
    by_contra! hu
    have ha : (s:ℝ)+1 ≤ t := by exact_mod_cast (show s+1 ≤ t by omega)
    have hd : (k:ℝ) ≤ h := by exact_mod_cast hk
    unfold Sep.delta at he
    linarith only [ha,hd,h1,h2,he]
  have hv : k=h := by
    by_contra hu
    have ha : (k:ℝ)+1 ≤ h := by exact_mod_cast (show k+1 ≤ h by omega)
    have hd : (s:ℝ) ≤ t := by exact_mod_cast ht
    unfold Sep.delta at he
    linarith only [ha,hd,h1,h2,he]
  exact ⟨by omega,hv⟩

theorem slope (D : type_of% @Sep.measure) {B t k s h : ℕ} (hb : 8 ≤ B)
    (ht : s ≤ t) (he : |Sep.delta t k - Sep.delta s h| ≤ 44/2^B) :
    (t=s ∧ k=h) ∨ Later B t k s h := by
  by_cases hk : k ≤ h
  · exact Or.inl (order_clocks ht hk
      (lt_of_le_of_lt ((le_abs_self _).trans he) (small_delta hb)))
  have hv : 0 < k-h := by omega
  have hd : |Sep.delta (t-s) (k-h)| ≤ 44/2^B := by
    rw [show Sep.delta (t-s) (k-h) = Sep.delta t k - Sep.delta s h by
      unfold Sep.delta;rw [Nat.cast_sub ht,Nat.cast_sub (by omega : h≤k)];ring]
    exact he
  have ho : ¬(t-s ≤ k-h ∨ 2*(k-h) ≤ t-s) :=
    fun h' => (lt_of_le_of_lt hd (small_delta hb)).not_ge (Sep.not_close hv h')
  refine Or.inr ⟨by omega,by omega,by omega,?_⟩
  have h1 := (D (u:=t-s) hv).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul,mul_comm] at h1
  exact_mod_cast h1
end Coverage.Pay
