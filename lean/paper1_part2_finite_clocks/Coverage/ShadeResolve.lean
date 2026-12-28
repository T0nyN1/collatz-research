import Coverage.ShadeSum
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

def series (f : ℕ → ℝ) (n : ℕ) := ∑' j, sweep f j n

theorem shade_resolve_of (S : type_of% @shade_sum) :
    ∀ {s : ℝ} {f : ℕ → ℝ}, 0≤s → s<1 → Light s f →
      Light s (series f) ∧ total s (series f)≤(1-rate s)⁻¹*total s f ∧
      ∀ n, series f n=f n+pairAvg (series f) n := by
  intro s f hs hu hf
  obtain ⟨ha,hb,hc⟩ := S hs hu hf
  have hab (n : ℕ) : Summable (fun j => |sweep f j n|) := by
    have he := (ha n).mul_right (toll s n)
    simpa only [charge,div_mul_cancel₀ _ (toll_pos s n).ne'] using he
  have he (n : ℕ) : Summable (fun j => sweep f j n) := (hab n).of_abs
  have hh (n : ℕ) : charge s (series f) n ≤ ∑' j, charge s (sweep f j) n := by
    have hn : |series f n|≤∑' j, |sweep f j n| := by
      have hi : Summable fun j => ‖sweep f j n‖ := by simpa [Real.norm_eq_abs] using hab n
      simpa only [Real.norm_eq_abs,series] using norm_tsum_le_tsum_norm hi
    simp only [charge,div_eq_mul_inv,(hab n).tsum_mul_right]
    exact mul_le_mul_of_nonneg_right hn (inv_nonneg.mpr (toll_pos _ _).le)
  have hq := Summable.of_nonneg_of_le (charge_nn s (series f)) hh hb
  refine ⟨hq,(hq.tsum_le_tsum hh hb).trans hc,?_⟩
  intro n
  change (∑' j, sweep f j n) = _
  rw [(he n).tsum_eq_zero_add]
  simp only [sweep,pairAvg,div_eq_mul_inv,((he (2*n)).add (he (2*n+1))).tsum_mul_right,
    (he (2*n)).tsum_add (he (2*n+1)),series]

theorem shade_resolve (hs : 0≤s) (hu : s<1) (hf : Light s f) :
    Light s (series f) ∧ total s (series f)≤(1-rate s)⁻¹*total s f ∧
    ∀ n, series f n=f n+pairAvg (series f) n :=
  shade_resolve_of shade_sum hs hu hf

end
end Coverage.Shade
