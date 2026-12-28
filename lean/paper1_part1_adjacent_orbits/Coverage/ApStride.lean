import Coverage.ApLadder
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}
variable {m i j : ℕ}

theorem ap_stride_of (P : type_of% @ap_pick) :
    ∀ {f : ℕ → ℝ} {d x p : ℕ}, 0<p → HPeriod (strand f d x) p →
      ApGood f (d*p) x := by
  intro f d x p hp h
  unfold HPeriod HNear strand at h
  have ht := P h hp 0
  unfold strand at ht
  unfold ApGood HPeriod HNear strand
  simpa only [add_zero,mul_assoc,mul_add,mul_one] using ht

theorem ap_stride (hp : 0<p) (h : HPeriod (strand f d x) p) :
    ApGood f (d*p) x :=
  ap_stride_of ap_pick hp h

end
end Coverage.Shade
