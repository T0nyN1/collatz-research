import Coverage.Price
import Mathlib.Analysis.Real.Sqrt
namespace Coverage.Pay
open Real
noncomputable section

def rho : ℝ := 967/1000
def z (v : ℝ) := 5*v-21
def Z (v : ℝ) := if 6 ≤ v then √(z v) else 0

theorem rho_pos : 0 < rho := by norm_num [rho]
theorem rho_lt : rho < 1 := by norm_num [rho]
theorem rho_21 : rho^21 ≤ 1/2 := by norm_num [rho]
theorem Z_nn (v : ℝ) : 0 ≤ Z v := by unfold Z;split <;>positivity

theorem Z_three {v : ℝ} (hv : 6 ≤ v) : 3 ≤ Z v := by
  rw [Z,ite_eq_left hv]
  exact (show (3:ℝ) = √9 by norm_num).le.trans
    (Real.sqrt_le_sqrt (by unfold z;linarith))

theorem tangent (v a b : ℝ) (hv : 0 ≤ v) (ha : 0 ≤ a) :
    2*b*√v*√a ≤ b^2*v + a := by
  nlinarith only [sq_nonneg (b*√v-√a),Real.sq_sqrt ha,
    congrArg (fun u : ℝ => b^2*u) (Real.sq_sqrt hv)]

theorem sqrt_life {v : ℝ} (hv : 6 ≤ v) :
    Z (v/2) + Z (grow v) ≤ 2*rho*Z v := by
  have hg : 6 ≤ grow v := by unfold grow;linarith
  have hv' : 0 < z v := by unfold z;linarith
  have hg' : 0 ≤ z (grow v) := by unfold z;linarith
  rw [Z,Z,Z,ite_eq_left hv,ite_eq_left hg,rho]
  by_cases he : 6 ≤ v/2
  · rw [ite_eq_left he]
    have he' : 0 ≤ z (v/2) := by unfold z;linarith
    have h1 := tangent (z v) (z (v/2)) (707/1000) hv'.le he'
    have h2 := tangent (z v) (z (grow v)) (1225/1000) hv'.le hg'
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hv')
    rw [mul_add,←mul_assoc,show √(z v)*(2*(967/1000))*√(z v) = 2*(967/1000)*z v by
      rw [mul_comm (√(z v)),mul_assoc,←sq,Real.sq_sqrt hv'.le]]
    unfold z grow at *
    linarith only [h1,h2,hv]
  · rw [ite_eq_right he,zero_add]
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hg',mul_pow,Real.sq_sqrt hv'.le]
    unfold z grow
    linarith only [hv]
end
end Coverage.Pay
