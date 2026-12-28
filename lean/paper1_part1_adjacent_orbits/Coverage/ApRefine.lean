import Coverage.ApLadder
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}

theorem ap_refine_of (L : type_of% @ap_ladder) :
    ∀ {f : ℕ → ℝ} {d x k : ℕ}, ApGood f d x → 0<k → ∀ j, ApGood f (d*k) (x+d*j) := by
  intro f d x k h hk j
  have ha := L h hk (show j ≡ j+k [MOD 1] by unfold Nat.ModEq;omega)
  unfold ApGood HPeriod strand
  convert ha using 1
  · funext n
    unfold strand
    ring_nf
  · funext n
    unfold strand
    ring_nf

theorem ap_refine (h : ApGood f d x) (hk : 0<k) (j : ℕ) :
    ApGood f (d*k) (x+d*j) :=
  ap_refine_of ap_ladder h hk j

theorem ApGood.factor (h : ApGood f d x) (hk : 0<k) : ApGood f (d*k) x := by
  simpa only [mul_zero,add_zero] using ap_refine h hk 0

end
end Coverage.Shade
