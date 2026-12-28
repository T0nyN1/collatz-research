import Coverage.FourthAnchorEscape
namespace Coverage.CoprimeAttack.Fourth
set_option maxRecDepth 10000

theorem pell_growth (t : ℕ) : (pell t:ℝ) ≤ 2*(29/12:ℝ)^t := by
  induction t using Nat.twoStepInduction with
  | zero => norm_num [pell]
  | one => norm_num [pell]
  | more n h₀ h₁ =>
    rw [pell,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_succ,pow_succ]
    rw [pow_succ] at h₁
    linarith only [h₀,h₁,show 0 ≤ (29/12:ℝ)^n by positivity]

set_option exponentiation.threshold 1500 in
theorem choose_stage {q : ℕ} (hq : 10^540<q) :
    ∃ t:ℕ, 1300 ≤ t ∧ (39/16:ℝ)^t ≤ q ∧ (q:ℝ) < (39/16:ℝ)^(t+1) := by
  have e : ∃ t:ℕ, (q:ℝ) < (39/16:ℝ)^(t+1) := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (q:ℝ) (by norm_num : 1 < (39/16:ℝ))
    exact ⟨k,hk.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))⟩
  have h₀ : (39/16:ℝ)^1300 ≤ q := by
    have hp : (39/16:ℝ)^1300 ≤ (10:ℝ)^540 := by
      rw [div_pow,div_le_iff₀ (by positivity)]
      exact_mod_cast (show 39^1300 ≤ (10:ℕ)^540*16^1300 by decide +kernel)
    exact hp.trans (by exact_mod_cast hq.le)
  let k := Nat.find e
  have hk : (q:ℝ) < (39/16:ℝ)^(k+1) := Nat.find_spec e
  have hs : 1300 ≤ k := by
    by_contra! hn
    exact hk.not_ge ((pow_le_pow_right₀ (by norm_num : 1 ≤ (39/16:ℝ))
      (by omega : k+1 ≤ 1300)).trans h₀)
  refine ⟨k,hs,?_,hk⟩
  have ht : ¬ (q:ℝ) < (39/16:ℝ)^(k-1+1) :=
    Nat.find_min e (show k-1 < k by omega)
  rwa [Nat.sub_add_cancel (by omega : 1≤k),not_lt] at ht

set_option exponentiation.threshold 1500 in
theorem stage_room {t : ℕ} (ht : 1300 ≤ t) :
    6*((t:ℝ)+1)*(29/12:ℝ)^t ≤ (39/16:ℝ)^t := by
  induction t,ht using Nat.le_induction with
  | base =>
    rw [div_pow,div_pow,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show 6*(1300+1)*29^1300*16^1300 ≤ (39:ℕ)^1300*12^1300 by decide +kernel)
  | succ k hk ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have hp : (1300:ℝ) ≤ k := by exact_mod_cast hk
    have hl : 6*((k:ℝ)+1+1)*(29/12) ≤ 6*(k+1)*(39/16) := by linarith
    linarith only [ih,mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (29/12:ℝ)^k)]

theorem stage_base : (16:ℝ)^25*(39/16:ℝ)^6 < (53/50:ℝ)^1300 := by
  have h₁ : (335:ℝ) < (53/50:ℝ)^100 := by norm_num
  have h₂ : (16:ℝ)^25*(39/16:ℝ)^6 < (335:ℝ)^13 := by norm_num
  rw [show (1300:ℕ)=100*13 by decide,pow_mul]
  exact h₂.trans_le (pow_le_pow_left₀ (by positivity) h₁.le _)

theorem stage_gain {t : ℕ} (ht : 1300 ≤ t) :
    (16:ℝ)^25*(39/16:ℝ)^(6*(t+1)) < (36/29:ℝ)^(25*t) := by
  have hh : (53/50:ℝ)^1300 ≤ (53/50:ℝ)^t :=
    pow_le_pow_right₀ (by norm_num : 1 ≤ (53/50:ℝ)) ht
  have hs : (53/50:ℝ)*(39/16)^6 ≤ (36/29)^25 := by norm_num
  have hd := pow_le_pow_left₀ (by positivity) hs t
  rw [mul_pow] at hd
  rw [pow_mul,pow_mul (36/29:ℝ),pow_succ' ((39/16:ℝ)^6) t,←mul_assoc]
  exact (mul_lt_mul_of_pos_right (stage_base.trans_le hh) (by positivity)).trans_le hd

end Coverage.CoprimeAttack.Fourth

