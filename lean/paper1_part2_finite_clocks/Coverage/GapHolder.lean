import Coverage.GapUnit
import Coverage.GapBeyond
import Coverage.ClockSupport
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem gap_holder_of (B : type_of% @gap_beyond) :
    ∀ {d x p k s : ℕ}, ∀ w : StopWalk d x p s 0, s≤k → ∀ r,
    (stopOver w k k r)^3 ≤ (hits (skewed d x p (k+r)) k)^2*stopCube w k k := by
  intro d x p k s w hk r
  let f (n : ℕ) := atStop w k n-r
  apply (sum_bound f (2^k)).trans
  apply Nat.mul_le_mul
  · apply Nat.pow_le_pow_left
    apply card_le_card
    intro n hn
    obtain ⟨hu,hv⟩ := mem_filter.mp hn
    unfold f at hv
    refine mem_filter.mpr ⟨hu,B ?_⟩
    have h0 := stop_value w hk (by omega : 0<atStop w k n)
    omega
  apply sum_le_sum
  intro n _
  exact Nat.pow_le_pow_left (Nat.sub_le _ _) 3

theorem gap_holder (w : StopWalk d x p s 0) (hk : s≤k) (r : ℕ) :
    (stopOver w k k r)^3 ≤ (hits (skewed d x p (k+r)) k)^2*stopCube w k k :=
  gap_holder_of gap_beyond w hk r

end
end Coverage.Shade
