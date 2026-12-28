import Coverage.ValeSign
namespace Coverage.CoprimeAttack.Trio
open Coverage.Direct
noncomputable section

theorem trio_cubic {u : ℝ} (h : -1 ≤ u) :
    125*(u-u^3) ≤ 49-u ∧ 125*(u-u^3) ≤ 49+u := by
  rcases le_total 0 u with hu | hu
  · have hv := mul_nonneg (sq_nonneg (u-29/50)) (show 0 ≤ u+2*(29/50) by linarith)
    constructor <;> linarith only [hu,hv]
  have hv := mul_nonpos_of_nonpos_of_nonneg hu
    (mul_nonneg (show 0 ≤ 1+u by linarith) (show 0 ≤ 1-u by linarith))
  constructor <;> linarith only [h,hu,hv]

theorem trio_shape {z : ℝ} (hz : 1 < z) (he : z < 3/2) : |valeG z| ≤ 1/125 := by
  have hl : 48 < valeAxis z := by
    rw [←show valeAxis 1=48 by norm_num [valeAxis,valeX]]
    exact vale_incr le_rfl hz
  have hu : valeAxis z < 50 := by
    rw [←show valeAxis (3/2)=50 by norm_num [valeAxis,valeX]]
    exact vale_incr hz.le he
  have h0 : 0 < valeAxis z := by linarith
  have h2 : valeAxis z*valeG z = (valeAxis z-48)*(valeAxis z-49)*(valeAxis z-50) := by
    unfold valeG valeAxis
    linarith only [vale_cross (by linarith : 0<z)]
  have h3 := (trio_cubic (u:=valeAxis z-49) (by linarith)).2
  have h5 := (trio_cubic (u:=49-valeAxis z) (by linarith)).1
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ h0 <;> linarith only [h2,h3,h5]

theorem trio_sign_of (S : type_of% @vale_sign) (G : type_of% @trio_shape)
    (n : ℕ) {z : ℝ} (hz : 1 < z) (he : z < 3/2) :
    |valeForm n z/z| ≤ 49/125^n ∧
    (z < 4/3 → valeForm n z/z < 0) ∧
    (4/3 < z → 0 < valeForm n z/z) := by
  refine ⟨?_,(S n hz he).2⟩
  have h0 : 0 < z := by linarith
  obtain ⟨_,hl,hu,_⟩ := vale_shape hz he
  have hk : |valeC n z| ≤ 49 := by
    rw [abs_le,valeC,valeK]
    split <;> push_cast <;> constructor <;> linarith
  rw [valeForm,abs_div,abs_of_pos h0,abs_mul,abs_pow]
  calc
    _ ≤ |valeG z|^n*|valeC n z| := div_le_self (by positivity) hz.le
    _ ≤ (1/125)^n*49 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (G hz he) n)
      hk (abs_nonneg _) (by positivity)
    _ = _ := by rw [div_pow,one_pow];ring

theorem trio_sign (n : ℕ) {z : ℝ} (hz : 1 < z) (he : z < 3/2) :
    |valeForm n z/z| ≤ 49/125^n ∧
    (z < 4/3 → valeForm n z/z < 0) ∧
    (4/3 < z → 0 < valeForm n z/z) :=
  trio_sign_of vale_sign trio_shape n hz he
end
end Coverage.CoprimeAttack.Trio
