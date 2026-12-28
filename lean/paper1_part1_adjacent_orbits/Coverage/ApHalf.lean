import Coverage.ApEven
import Coverage.ApRefine
import Coverage.ApMove
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}

theorem ap_half_of (E : type_of% @ap_even) (R : type_of% @ap_refine)
    (M : type_of% @ap_move) :
    ∀ {f : ℕ → ℝ} {d x y : ℕ}, Preserved f → ApGood f d x →
      x ≡ 2*y [MOD d] → ApGood f d y := by
  intro f d x y hf h he
  have hu := R (M h he) (by decide : 0<2) 0
  rw [mul_zero,add_zero] at hu
  exact (E hf hu).1 y rfl

theorem ap_half (hf : Preserved f) (h : ApGood f d x) (he : x ≡ 2*y [MOD d]) :
    ApGood f d y := ap_half_of ap_even ap_refine ap_move hf h he

theorem ap_unscale (hf : Preserved f) (h : ApGood f d (2^k*x)) :
    ApGood f d x := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (ap_half hf h (Nat.ModEq.refl _))

end
end Coverage.Shade
