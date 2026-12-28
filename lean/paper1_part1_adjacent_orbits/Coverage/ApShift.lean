import Coverage.ApPick
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}

theorem ap_shift_of (P : type_of% @ap_pick) :
    ∀ {f : ℕ → ℝ} (k : ℕ), Light 1 (fun n => f (n+k)) ↔ Light 1 f := by
  intro f k
  constructor
  · intro h
    unfold Light
    apply (summable_nat_add_iff k).mp
    refine Summable.of_nonneg_of_le (fun _ => charge_nn _ _ _) ?_ h
    intro n
    rw [charge_one,charge_one]
    apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  intro h
  have ht := P h (by decide : 0<1) k
  unfold strand at ht
  simpa only [one_mul] using ht

theorem ap_shift (k : ℕ) : Light 1 (fun n => f (n+k)) ↔ Light 1 f :=
  ap_shift_of ap_pick k

end
end Coverage.Shade
