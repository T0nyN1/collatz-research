import Coverage.ShadeRing
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

open scoped Classical
variable {P : ℕ → Prop}

theorem shade_prefix_of (R : type_of% @shade_ring) :
    ∀ {P : ℕ → Prop}, Summable (dyadic P) → LightSet P := by
  intro P h
  let v := charge high (flag P)
  let w := fun j => dyadic P (j+1)*radixH
  have hw : Summable w := ((summable_nat_add_iff 1).mpr h).mul_right radixH
  have hh (k : ℕ) : runSum v (2^k) ≤ v 0 + runSum w k := by
    induction k with
    | zero => simp [runSum]
    | succ k ih =>
      rw [two_next,run_succ,←add_assoc]
      unfold runSum at *
      rw [sum_range_add]
      exact add_le_add ih (R P k)
  apply summable_of_sum_range_le (c:=v 0+∑' j, w j) (charge_nn _ _)
  intro n
  have hu : runSum v n ≤ runSum v (2^n) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.lt_two_pow_self.le))
      (fun i _ _ => charge_nn _ _ _)
  exact hu.trans ((hh n).trans (add_le_add le_rfl
    (hw.sum_le_tsum (range n) (fun j _ => mul_nonneg (dyadic_nn _ _) radix_pos.le))))

theorem shade_prefix (h : Summable (dyadic P)) : LightSet P :=
  shade_prefix_of shade_ring h

end
end Coverage.Shade
