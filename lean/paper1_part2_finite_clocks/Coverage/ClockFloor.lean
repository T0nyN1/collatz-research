import Coverage.ClockTax
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

theorem tax_mono (x : ℕ) (h : i ≤ k) : evenTax i x ≤ evenTax k x := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => rw [tax_step];split <;> omega

theorem tax_height (k x : ℕ) : x ≤ evenTax k x*orbit T k x := by
  induction k with
  | zero => simp [evenTax]
  | succ k ih =>
    apply ih.trans
    rw [tax_step,orbit_succ']
    by_cases h : orbit T k x%2=0
    · rw [ite_eq_left h,show 2*evenTax k x*T (orbit T k x)=evenTax k x*(2*T (orbit T k x)) by ring,
        show 2*T (orbit T k x)=orbit T k x by rw [T,ite_eq_left h];omega]
    rw [ite_eq_right h]
    apply Nat.mul_le_mul_left
    rw [T,ite_eq_right h]
    omega

theorem clock_floor (x : ℕ) (h : i ≤ k) : x ≤ evenTax k x*orbit T i x :=
  (tax_height i x).trans (Nat.mul_le_mul_right _ (tax_mono x h))

end
end Coverage.Shade
