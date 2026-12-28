import Coverage.ClockFlip
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem gap_one_step (d x p k n : ℕ) :
    weightGap d x p k n ≤ weightGap d x p (k+1) n+1 := by
  unfold weightGap Pay.width
  rw [step_count,step_count]
  omega

theorem gap_distance (d x p k n r : ℕ) :
    weightGap d x p k n ≤ weightGap d x p (k+r) n+r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := gap_one_step d x p (k+r) n
    rw [←Nat.add_assoc k r 1]
    omega

theorem gap_beyond (h : r<weightGap d x p k n) : skewed d x p (k+r) n := by
  unfold skewed
  have := gap_distance d x p k n r
  omega

end
end Coverage.Shade
