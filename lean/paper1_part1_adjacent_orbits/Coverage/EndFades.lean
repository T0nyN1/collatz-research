import Coverage.EndLimit
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem end_fades_of (S : type_of% @end_sweep) :
    ∀ {f : ℕ → ℝ}, Fades f → ∀ n, Tendsto (fun j => sweep f j n) atTop (𝓝 0) := by
  intro f h n
  let q (j : ℕ) := massAt f (j+n)*(2:ℝ)^n
  have hz : Tendsto q atTop (𝓝 0) := by
    unfold Fades at h
    simpa only [Function.comp_def,zero_mul,q] using
      (h.comp (tendsto_add_atTop_nat n)).mul_const ((2:ℝ)^n)
  have hm : Tendsto (fun j => -q j) atTop (𝓝 0) := by simpa only [neg_zero] using hz.neg
  have ha (j : ℕ) : |sweep f j n|≤q j :=
    (mass_term _ n).trans (mul_le_mul_of_nonneg_right (S f n j) (by positivity))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hm hz
    (fun j => (abs_le.mp (ha j)).1) (fun j => (abs_le.mp (ha j)).2)

theorem end_fades (h : Fades f) (n : ℕ) :
    Tendsto (fun j => sweep f j n) atTop (𝓝 0) := end_fades_of end_sweep h n

end
end Coverage.Shade
