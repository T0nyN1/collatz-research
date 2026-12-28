import Coverage.FourthPowerScale
namespace Coverage.CoprimeAttack.Fourth

theorem stage_mass {m q t : ℕ} (h : q ≤ t+1+(t+1+m/3^t)*pell t)
    (hp : (pell t:ℝ) ≤ 2*(29/12:ℝ)^t)
    (hs : 6*((t:ℝ)+1)*(29/12:ℝ)^t ≤ q) :
    (q:ℝ)*(36/29:ℝ)^t ≤ 4*m := by
  let R := (29/12:ℝ)^t
  have hr : 1 ≤ R := one_le_pow₀ (by norm_num : 1 ≤ (29/12:ℝ))
  have h₁ : (q:ℝ) ≤ t+1+(t+1+↑(m/3^t:ℕ))*(pell t:ℝ) := by exact_mod_cast h
  have h₂ : (↑(m/3^t:ℕ):ℝ)*3^t ≤ m := by exact_mod_cast Nat.div_mul_le_self m (3^t)
  have h₃ := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ (t:ℝ)+1+↑(m/3^t:ℕ) by positivity)
  have h₄ := le_mul_of_one_le_right (show 0 ≤ (t:ℝ)+1 by positivity) hr
  have hq : (q:ℝ) ≤ 4*↑(m/3^t:ℕ)*R := by
    change 6*((t:ℝ)+1)*R ≤ q at hs
    change _ ≤ _*(2*R) at h₃
    linarith only [h₁,h₃,h₄,hs]
  have he : R*(36/29:ℝ)^t = (3:ℝ)^t := by unfold R;rw [←mul_pow];norm_num
  exact (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (36/29:ℝ)^t)).trans
    (by rw [mul_assoc,he,mul_assoc];exact mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem stage_power {q m t : ℕ} (hq : 0<q)
    (h : (q:ℝ)*(36/29:ℝ)^t ≤ 4*m)
    (hu : (q:ℝ) < (39/16:ℝ)^(t+1))
    (hg : (16:ℝ)^25*(39/16:ℝ)^(6*(t+1)) < (36/29:ℝ)^(25*t)) :
    4^25*q^31 < m^25 := by
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg q) hu.le 6
  have h₂ := pow_le_pow_left₀ (by positivity) h 25
  rw [←pow_mul,Nat.mul_comm (t+1)] at h₁
  have h₃ := (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (16:ℝ)^25)).trans_lt hg
  rw [Nat.mul_comm 25 t,pow_mul (36/29:ℝ)] at h₃
  rw [mul_pow,mul_pow] at h₂
  have hm : (4:ℝ)^25*q^31 < (m:ℝ)^25 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (4:ℝ)^25 by positivity)
    calc
      _ = (q:ℝ)^25*(16^25*q^6) := by
        rw [←mul_assoc,←mul_pow (4:ℝ),show (4:ℝ)*4=16 by norm_num]
        ring
      _ < _ := (mul_lt_mul_of_pos_left h₃ (by positivity : 0<(q:ℝ)^25)).trans_le h₂
  exact_mod_cast hm

theorem fourth_power_width_of (Arg0 : type_of% @choose_stage) (Arg1 : type_of% @pell_bound) (Arg2 : type_of% @stage_room) (Arg3 : type_of% @stage_gain) {p q : ℕ} {y a : ℕ → ℤ} (b : Board p q y a)
    (hq : 10^540 < q) : 4^25*q^31 < width q y ^ 25 := by
  obtain ⟨t,ht,hl,hu⟩ := Arg0 hq
  have hp := stage_mass (Arg1 b t) (pell_growth t) ((Arg2 ht).trans hl)
  exact stage_power (by have := b.band.size;omega) hp hu (Arg3 ht)

theorem fourth_power_width {p q : ℕ} {y a : ℕ → ℤ} (b : Board p q y a)
    (hq : 10^540 < q) : 4^25*q^31 < width q y ^ 25 :=
  fourth_power_width_of choose_stage pell_bound stage_room stage_gain b hq

end Coverage.CoprimeAttack.Fourth

