import Coverage.AffineSpill
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t u v r s C H M Q : ℕ}
open Real

def FitsPrice (k p : ℕ) := 64*(3*k+1)*(clockC k*p)^2 ≤ 4^k

theorem affine_split {V h B : ℝ} (hV : 0≤V) (hh : 0≤h)
    (h1 : h^2≤2*C*(p*h+B)) (h2 : 64*V*((C:ℝ)*p)^2≤4^k)
    (h3 : 16*V*C*B≤4^k) : 4*V*h^2≤4^k := by
  rcases le_total h (4*(C:ℝ)*p) with hi|hi
  · apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hi 2)
      (show (0:ℝ)≤4*V by positivity)).trans
    linarith only [h2]
  have hs : h^2≤4*C*B := by linarith only [h1,mul_le_mul_of_nonneg_right hi hh]
  linarith only [mul_le_mul_of_nonneg_left hs hV,h3]

theorem affine_cost (h : 16*(3*k+1)*C*2^k≤3^k) :
    16*(3*(k:ℝ)+1)*C*(8/3:ℝ)^k≤4^k := by
  have he : (16:ℝ)*(3*(k:ℝ)+1)*C*2^k≤3^k := by exact_mod_cast h
  rw [div_pow,←mul_div_assoc,div_le_iff₀ (by positivity),
    show (8:ℝ)^k=2^k*4^k by rw [←mul_pow];norm_num]
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ)≤4^k)]

theorem affine_absorb_of (A : type_of% @affine_spill) (S : type_of% @affine_scale) :
    ∀ {d p k : ℕ}, Odd d → 29≤k → FitsPrice k p → ∀ x,
    4*(3*k+1)*(hits (spilled d x p k) k)^2 ≤ 4^k := by
  intro d p k hd hk hf x
  have h2 : (64:ℝ)*(3*(k:ℝ)+1)*((clockC k:ℝ)*p)^2≤4^k := by
    unfold FitsPrice at hf;exact_mod_cast hf
  exact_mod_cast affine_split (by positivity) (by positivity) (A hd k x p) h2
    (affine_cost (S hk))

theorem affine_absorb (hd : Odd d) (hk : 29≤k) (hf : FitsPrice k p) (x : ℕ) :
    4*(3*k+1)*(hits (spilled d x p k) k)^2 ≤ 4^k :=
  affine_absorb_of affine_spill affine_scale hd hk hf x

end
end Coverage.Shade
