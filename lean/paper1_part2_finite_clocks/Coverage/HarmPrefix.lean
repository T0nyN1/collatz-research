import Coverage.HarmRing
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem harm_prefix_of (T : type_of% @end_total) (R : type_of% @harm_ring) :
    ∀ {f : ℕ → ℝ}, Light 1 f ↔ Summable (massAt f) := by
  intro f
  refine ⟨fun h => (T h).1,?_⟩
  intro h
  let v := charge 1 f
  let w := fun j => massAt f (j+1)*2
  have hw : Summable w := ((summable_nat_add_iff 1).mpr h).mul_right (2:ℝ)
  have hh (k : ℕ) : runSum v (2^k) ≤ v 0 + runSum w k := by
    induction k with
    | zero => simp [runSum]
    | succ k ih =>
      rw [two_next,run_succ,←add_assoc]
      unfold runSum at *
      rw [sum_range_add]
      exact add_le_add ih (R f k)
  apply summable_of_sum_range_le (c:=v 0+∑' j, w j) (charge_nn _ _)
  intro n
  have hu : runSum v n ≤ runSum v (2^n) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.lt_two_pow_self.le))
      (fun i _ _ => charge_nn _ _ _)
  exact hu.trans ((hh n).trans (add_le_add le_rfl
    (hw.sum_le_tsum (range n) (fun j _ => mul_nonneg (mass_nn _ _) (by norm_num)))))

theorem harm_prefix : Light 1 f ↔ Summable (massAt f) :=
  harm_prefix_of end_total harm_ring

end
end Coverage.Shade
