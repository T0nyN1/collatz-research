import Coverage.ShadeUnit
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem Light.cut (hf : Light s f) (hc : ∀ n, |g n|≤|f n|) : Light s g := by
  exact Summable.of_nonneg_of_le (charge_nn s g)
    (fun n => div_le_div_of_nonneg_right (hc n) (toll_pos _ _).le) hf

theorem Light.add (hf : Light s f) (hg : Light s g) : Light s (fun i => f i+g i) := by
  unfold Light at *
  refine Summable.of_nonneg_of_le (charge_nn _ _) ?_ (hf.add hg)
  intro i
  unfold charge
  rw [←add_div]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (toll_pos _ _).le

theorem Light.scale (t : ℝ) (hf : Light s f) : Light s (fun i => t*f i) := by
  unfold Light at *
  unfold charge
  simpa only [charge,abs_mul,mul_div_assoc] using hf.mul_left |t|

theorem Light.sub (hf : Light s f) (hg : Light s g) : Light s (fun i => f i-g i) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem arith_inj {b r : ℕ} (hr : r<b) : Function.Injective (fun n : ℕ => b*n+r) := by
  intro m n h
  exact Nat.eq_of_mul_eq_mul_left (show 0<b by omega) (Nat.add_right_cancel h)

theorem shade_space_of (U : type_of% @shade_unit) :
    ∀ {s : ℝ} {f : ℕ → ℝ}, 0≤s → Light s f → ∀ {b r : ℕ}, r<b →
      Light s (fun n => f (b*n+r)) := by
  intro s f hs hf b r hr
  unfold Light at *
  refine Summable.of_nonneg_of_le (charge_nn s _) ?_
    ((hf.comp_injective (arith_inj hr)).mul_left ((b:ℝ)^s))
  intro n
  exact U hs hr _ n

theorem shade_space (hs : 0≤s) (hf : Light s f) {b r : ℕ} (hr : r<b) :
    Light s (fun n => f (b*n+r)) := shade_space_of shade_unit hs hf hr

end
end Coverage.Shade
