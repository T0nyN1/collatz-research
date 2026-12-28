import Coverage.ClockTwin
import Coverage.ShadeRing
-- T307 (public copy): imports added (no longer provided through a pruned import chain)
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

theorem clock_sum_of (T0 : type_of% @clock_twin) :
    ∀ {d : ℕ}, Odd d → ∀ x p k, 2*moment1 d x p k ≤ moment1 d x p (k+1) ∧
      moment3 d x p (k+1) ≤ 2*moment3 d x p k+4*moment1 d x p k+moment1 d x p (k+1) := by
  intro d hd x p k
  have h1 := sum_le_sum (s:=range (2^k)) (fun n _ => (T0 hd x p k n).1)
  have h3 := sum_le_sum (s:=range (2^k)) (fun n _ => (T0 hd x p k n).2)
  simp only [sum_add_distrib,←mul_sum] at h1 h3
  unfold moment1 moment3
  rw [two_next,sum_range_add,sum_range_add]
  exact ⟨h1,by rw [←add_assoc];exact h3⟩

theorem clock_sum (hd : Odd d) (x p k : ℕ) :
    2*moment1 d x p k ≤ moment1 d x p (k+1) ∧
      moment3 d x p (k+1) ≤ 2*moment3 d x p k+4*moment1 d x p k+moment1 d x p (k+1) :=
  clock_sum_of clock_twin hd x p k

end
end Coverage.Shade
