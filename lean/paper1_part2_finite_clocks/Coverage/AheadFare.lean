import Coverage.AffineWide
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem weight_jump (H : type_of% @affine_fare) (k x : ℕ) :
    clockWeight (k+1) x≤2*clockWeight k x ∧
    clockFare (k+1) x≤clockFare k x+clockWeight k x/2 := by
  rw [(H k x).1,(H k x).2]
  split_ifs <;> constructor <;> linarith only [weight_pos k x]

theorem ahead_fare_of (H : type_of% @affine_fare) :
    ∀ k l x : ℕ, clockFare (k+l) x≤clockFare k x+((2:ℝ)^l-1)/2*clockWeight k x := by
  intro k l x
  induction l generalizing k with
  | zero => simp
  | succ l ih =>
    obtain ⟨hw,hg⟩ := weight_jump H k x
    rw [show k+(l+1)=k+1+l by omega,pow_succ]
    have hp : (0:ℝ)≤2^l-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    linarith only [ih (k+1),hg,mul_le_mul_of_nonneg_left hw hp]

theorem ahead_fare (k l x : ℕ) :
    clockFare (k+l) x≤clockFare k x+((2:ℝ)^l-1)/2*clockWeight k x :=
  ahead_fare_of affine_fare k l x

end
end Coverage.Shade
