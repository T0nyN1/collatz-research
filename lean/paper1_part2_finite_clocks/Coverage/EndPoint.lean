import Coverage.EndSweep
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem mass_term (f : ℕ → ℝ) (n : ℕ) : |f n|≤massAt f n*(2:ℝ)^n := by
  unfold massAt
  rw [div_mul_cancel₀ _ (by positivity)]
  exact single_le_sum (f:=fun i => |f i|) (fun i _ => abs_nonneg _)
    (mem_range.mpr Nat.lt_two_pow_self)

theorem end_point_of (S : type_of% @end_sweep) :
    ∀ {f : ℕ → ℝ}, Summable (massAt f) → ∀ n,
      Summable (fun j => |sweep f j n|) := by
  intro f h n
  have hb := ((summable_nat_add_iff n).mpr h).mul_right ((2:ℝ)^n)
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ hb
  intro j
  exact (mass_term _ n).trans (mul_le_mul_of_nonneg_right (S f n j) (by positivity))

theorem end_point (h : Summable (massAt f)) (n : ℕ) :
    Summable (fun j => |sweep f j n|) := end_point_of end_sweep h n

end
end Coverage.Shade
