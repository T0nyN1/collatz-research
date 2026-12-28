import Coverage.ShadeShrink
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem shade_zero_of (S : type_of% @shade_shrink) :
    ∀ {s : ℝ} {f : ℕ → ℝ}, 0≤s → s<1 → Light s f → pairAvg f=f → ∀ n, f n=0 := by
  intro s f hs hu hf he n
  have h := (S hs hf).2
  rw [he] at h
  by_contra hn
  have hp : 0<total s f := by
    unfold Light at hf
    exact hf.tsum_pos (charge_nn _ _) n
      (div_pos (abs_pos.mpr hn) (toll_pos _ _))
  exact (mul_lt_of_lt_one_left hp (rate_below hu)).not_ge h

theorem shade_zero (hs : 0≤s) (hu : s<1) (hf : Light s f) (he : pairAvg f=f) :
    ∀ n, f n=0 := shade_zero_of shade_shrink hs hu hf he

end
end Coverage.Shade
