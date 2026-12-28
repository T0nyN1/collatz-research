import Coverage.AffineScale
import Coverage.ClockSpill
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t u v r s C H M Q : ℕ}
open Real

theorem affine_line (ha : 0<a) (i : ℕ) :
    log ((a:ℝ)+clockFare i a)=Sep.delta i (odds i a)+log (orbit T i a) := by
  have h := positive_orbit ha i
  rw [fare_eq,log_mul (weight_pos _ _).ne' (by positivity)]
  unfold clockWeight Sep.delta
  rw [log_div (by positivity) (by positivity),log_pow,log_pow]

theorem affine_endpoint (ha : 0<a) (hb : 0<b) (he : orbit T i a=orbit T j b) :
    Sep.delta i (odds i a)-Sep.delta j (odds j b) =
      log ((a:ℝ)+clockFare i a)-log ((b:ℝ)+clockFare j b) := by
  rw [affine_line ha,affine_line hb,he]
  ring

theorem affine_difference {u v A B : ℝ} (ha : 0<A) (hu : A≤u) (hv : A≤v)
    (hg : |u-v|≤B) : |log u-log v| ≤ B/A := by
  have aux (x y : ℝ) (hx : A≤x) (hy : A≤y) (he : |x-y|≤B) : log x-log y ≤ B/A := by
    rw [←log_div (ha.trans_le hx).ne' (ha.trans_le hy).ne']
    apply (log_le_sub_one_of_pos (div_pos (ha.trans_le hx) (ha.trans_le hy))).trans
    refine le_trans (b:=B/y) ?_ (div_le_div_of_nonneg_left
      ((abs_nonneg _).trans he) ha hy)
    have h := (le_abs_self _).trans he
    have hh := ha.trans_le hy
    field_simp
    linarith
  exact abs_sub_le_iff.mpr ⟨aux _ _ hu hv hg,aux _ _ hv hu (by rw [abs_sub_comm];exact hg)⟩

end
end Coverage.Shade
