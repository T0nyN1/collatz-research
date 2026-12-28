import Coverage.ShadeCountRoot
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

def massAt (f : ℕ → ℝ) (k : ℕ) : ℝ := runSum (fun n => |f n|) (2^k) / (2:ℝ)^k
def Fades (f : ℕ → ℝ) : Prop := Tendsto (massAt f) atTop (𝓝 0)

theorem mass_nn (f : ℕ → ℝ) (k : ℕ) : 0≤massAt f k :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)

theorem charge_one (f : ℕ → ℝ) (n : ℕ) :
    charge 1 f n=|f n|/((n:ℝ)+1) := by simp [charge,toll]

theorem end_layer (f : ℕ → ℝ) (K : ℕ) :
    massAt f K+runSum (massAt f) K/2 ≤ runSum (charge 1 f) (2^K) := by
  induction K with
  | zero => simp [runSum,massAt,charge_one]
  | succ k ih =>
    have h : (∑ i ∈ range (2^k),|f (2^k+i)|)/(2:ℝ)^(k+1) ≤
        ∑ i ∈ range (2^k),charge 1 f (2^k+i) := by
      rw [sum_div]
      apply sum_le_sum
      intro i hi
      rw [charge_one]
      apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      exact_mod_cast (show 2^k+i+1≤2^(k+1) by rw [two_next]; have := mem_range.mp hi;omega)
    have he : massAt f (k+1) = massAt f k/2 +
        (∑ i ∈ range (2^k),|f (2^k+i)|)/(2:ℝ)^(k+1) := by
      unfold massAt runSum
      rw [two_next,sum_range_add,add_div,pow_succ,div_mul_eq_div_div]
    rw [he,run_succ,two_next]
    unfold runSum at *
    rw [sum_range_add]
    linarith

end
end Coverage.Shade
