import Coverage.ClockFlip
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t u v r s C H M Q : ℕ}
open Real

def clockWeight (k a : ℕ) : ℝ := 2^k/3^odds k a

def clockFare (k a : ℕ) : ℝ := clockWeight k a * orbit T k a - a

theorem weight_pos (k a : ℕ) : 0 < clockWeight k a := by
  unfold clockWeight
  positivity

theorem fare_eq (k a : ℕ) :
    (a:ℝ)+clockFare k a=clockWeight k a*orbit T k a := by unfold clockFare;ring

theorem affine_fare (k a : ℕ) :
    clockWeight (k+1) a=(if orbit T k a%2=0 then 2 else 2/3)*clockWeight k a ∧
    clockFare (k+1) a=clockFare k a+
      (if orbit T k a%2=0 then 0 else clockWeight k a/3) := by
  have hw : clockWeight (k+1) a=(if orbit T k a%2=0 then 2 else 2/3)*clockWeight k a := by
    unfold clockWeight
    rw [step_count,pow_succ,pow_add]
    rcases Nat.mod_two_eq_zero_or_one (orbit T k a) with h|h <;>
      norm_num [h] <;> ring
  refine ⟨hw,?_⟩
  unfold clockFare
  rw [hw,orbit_succ']
  split
  · have he : (2:ℝ)*T (orbit T k a)=orbit T k a := by
      exact_mod_cast (show 2*T (orbit T k a)=orbit T k a by rw [T];split <;> omega)
    linear_combination clockWeight k a * he
  have he : (2:ℝ)*T (orbit T k a)=3*(orbit T k a:ℝ)+1 := by
    exact_mod_cast (show 2*T (orbit T k a)=3*orbit T k a+1 by rw [T];split <;> omega)
  linear_combination clockWeight k a / 3 * he

theorem fare_mono (a : ℕ) : Monotone (fun k => clockFare k a) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [(affine_fare k a).2]
  have hw := weight_pos k a
  split <;> linarith

theorem fare_nn (k a : ℕ) : 0≤clockFare k a := by
  have h := fare_mono a (Nat.zero_le k)
  simpa [clockFare,clockWeight,odds,orbit] using h

end
end Coverage.Shade
