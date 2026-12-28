import Coverage.AffineLower
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t u v r s C H M Q : ℕ}
open Real

theorem fits_wide (S : type_of% @affine_scale) (hk : 29≤k) (hl : 3^k*p≤4^k) :
    FitsPrice k p := by
  have h1 := (Nat.mul_le_mul_right p (S hk)).trans hl
  have hz : 4^k=(2^k)^2 := by rw [←pow_mul,mul_comm,pow_mul];rfl
  rw [hz,pow_two] at h1
  have h2 : 16*(3*k+1)*(clockC k*p)≤2^k := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<2^k)
    convert h1 using 1
    ring
  have h3 : 64*(3*k+1) ≤ (16*(3*k+1))^2 := by
    linarith only [Nat.zero_le k,Nat.zero_le (k^2)]
  unfold FitsPrice
  rw [hz]
  apply le_trans _ (Nat.pow_le_pow_left h2 2)
  rw [mul_pow (16*(3*k+1))]
  exact Nat.mul_le_mul_right _ h3

theorem affine_wide_of (A : type_of% @affine_lower) (S : type_of% @affine_scale) :
    ∀ {d p k : ℕ}, 0<d → 0<p → 29≤k → 3^k*p≤4^k → ∀ x,
    (2^k)^2 ≤ 4*(3*k+1)*(hits (late d x p k) k)^2 := by
  intro d p k hd hp hk hl x
  exact A hd hp hk (fits_wide S hk hl) x

theorem affine_wide (hd : 0<d) (hp : 0<p) (hk : 29≤k) (hl : 3^k*p≤4^k) (x : ℕ) :
    (2^k)^2 ≤ 4*(3*k+1)*(hits (late d x p k) k)^2 :=
  affine_wide_of affine_lower affine_scale hd hp hk hl x

end
end Coverage.Shade
