import Coverage.ShadeLedger
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

def corePower : ℝ := 4/5

theorem core_pos : 0<corePower := by norm_num [corePower]
theorem core_small : corePower<1 := by norm_num [corePower]

theorem fifth {x : ℝ} (hx : 0≤x) : (x^corePower)^5=x^4 := by
  rw [←Real.rpow_mul_natCast hx,show corePower*((5:ℕ):ℝ)=((4:ℕ):ℝ) by norm_num [corePower],
    Real.rpow_natCast]

theorem shade_radix (y : ℕ) :
    574349*toll corePower (2*y) ≤ 1000000*toll corePower y ∧
    (y%3=2 → 1383161*toll corePower ((2*y-1)/3) ≤ 1000000*toll corePower y) := by
  have scaled (a c : ℝ) (ha : 0≤a) (hc : 0≤c) (x : ℕ)
      (h : (x:ℝ)+1 ≤ c*(y+1)) (hb : a^5*c^4≤1000000^5) :
      a*toll corePower x≤1000000*toll corePower y := by
    have ht : a*c^corePower≤1000000 := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (5:ℕ)≠0)).mp
      rw [mul_pow,fifth hc]
      exact hb
    have he := Real.rpow_le_rpow (by positivity) h core_pos.le
    rw [Real.mul_rpow hc (by positivity)] at he
    apply (mul_le_mul_of_nonneg_left he ha).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ht (toll_pos corePower y).le
  constructor
  · exact scaled _ 2 (by norm_num) (by norm_num) _ (by push_cast;linarith) (by norm_num)
  · intro hy
    have h : ((2*y-1)/3+1)*3=2*(y+1) := by omega
    have he : (((2*y-1)/3:ℕ):ℝ)+1=(2/3:ℝ)*(y+1) := by
      have ha : ((((2*y-1)/3:ℕ):ℝ)+1)*3=2*((y:ℝ)+1) := by exact_mod_cast h
      linarith
    exact scaled _ (2/3) (by norm_num) (by norm_num) _ he.le (by norm_num)

end
end Coverage.Shade
