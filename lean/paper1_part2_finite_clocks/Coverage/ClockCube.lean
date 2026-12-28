import Coverage.ClockSum
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

theorem clock_cube_of (S : type_of% @clock_sum) :
    ∀ {d : ℕ}, Odd d → ∀ x p k, moment3 d x p k ≤ (3*k+1)*moment1 d x p k := by
  intro d hd x p k
  induction k with
  | zero => simp [moment3,moment1,weightGap,Pay.width,odds]
  | succ k ih =>
    obtain ⟨h1,h3⟩ := S hd x p k
    have he := Nat.mul_le_mul_left (3*k+3) h1
    linarith only [ih,h3,he]

theorem clock_cube (hd : Odd d) (x p k : ℕ) : moment3 d x p k ≤ (3*k+1)*moment1 d x p k :=
  clock_cube_of clock_sum hd x p k

end
end Coverage.Shade
