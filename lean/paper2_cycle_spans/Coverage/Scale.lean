import Coverage.Dense
import Coverage.Both
namespace Coverage.Sep
open Nat
noncomputable section

def Q : ℝ := 432*5529600

theorem scale_for {v : ℕ} (hv : 0 < v) :
    ∃ n : ℕ, 2*(v:ℝ) ≤ (4/3)^n ∧ (4/3:ℝ)^n < (8/3)*v := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2*(v:ℝ)) (by norm_num : (1:ℝ) < 4/3)
  have h : ∃ n : ℕ, 2*(v:ℝ) ≤ (4/3)^n := ⟨k,hk.le⟩
  have hi := Nat.find_spec h
  have hm := fun m (hm : m < Nat.find h) => Nat.find_min h hm
  generalize Nat.find h = n at hi hm
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
  refine ⟨n,hi,?_⟩
  cases n with
  | zero => rw [pow_zero];linarith
  | succ n =>
    rw [pow_succ]
    linarith only [lt_of_not_ge (hm n (by omega))]

set_option exponentiation.threshold 4000 in
theorem scale_cost {n j v : ℕ} (hj : 19*j ≤ 20*n+19)
    (hn : (4/3:ℝ)^n < (8/3)*v) : 2*Q^j ≤ (4*(v:ℝ))^80 := by
  have hq : 1 ≤ Q := by norm_num [Q]
  have h1 : Q^20 ≤ ((4/3:ℝ)^80)^19 := by norm_num [Q]
  have h2 : Q^j ≤ Q*((4/3:ℝ)^n)^80 := by
    apply (pow_le_pow_iff_left₀ (by unfold Q;positivity)
      (by unfold Q;positivity) (by decide : 19 ≠ 0)).mp
    calc
      _ = Q^(19*j) := by rw [mul_comm 19,pow_mul]
      _ ≤ Q^(20*n+19) := pow_le_pow_right₀ hq hj
      _ = Q^19 * (Q^20)^n := by rw [pow_add,pow_mul,mul_comm]
      _ ≤ Q^19 * (((4/3:ℝ)^80)^19)^n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold Q;positivity) h1 _) (by unfold Q;positivity)
      _ = _ := by rw [mul_pow]; simp only [←pow_mul];ring
  calc
    _ ≤ 2*(Q*((4/3:ℝ)^n)^80) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ ≤ 2*(Q*((8/3)*(v:ℝ))^80) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn.le _) (by unfold Q;positivity))
        (by norm_num)
    _ ≤ _ := by
      rw [mul_pow,mul_pow (4:ℝ),←mul_assoc,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by norm_num [Q]) (by positivity)

theorem scale_small {j v : ℕ} (h : 2*(v:ℝ) ≤ (4/3)^j) :
    (432:ℝ)^j*(v*(1/576)^j) ≤ 1/2 := by
  rw [mul_left_comm,←mul_pow,show (432:ℝ)*(1/576)=(4/3)⁻¹ by norm_num,inv_pow,←div_eq_mul_inv]
  rw [div_le_iff₀ (by positivity)]
  linarith only [h]

end
end Coverage.Sep
