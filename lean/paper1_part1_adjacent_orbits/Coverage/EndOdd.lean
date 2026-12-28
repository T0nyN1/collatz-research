import Coverage.EndConstant
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem Fades.sub (h : Fades f) (t : Fades g) : Fades (fun n => f n-g n) := by
  unfold Fades at *
  have hc := h.add t
  rw [add_zero] at hc
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (mass_nn _)
  intro k
  dsimp only [massAt,runSum]
  rw [←add_div,←sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun n _ => by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (f n) 0 (g n))) (by positivity)

theorem end_odd_of (D : type_of% @end_total) (P : type_of% @shade_pair)
    (T : type_of% @shade_triple) (R : type_of% @end_constant) :
    ∀ {f : ℕ → ℝ}, (∀ n, 0≤f n) → Steady f → Light 1 (defect f) →
      ∃ c : ℝ, 0≤c ∧ Fades (fun n => c-f (2*n+1)) := by
  intro f hg hf h
  have hp := (D (P zero_le_one hf h).1).1
  have ht := (D (T zero_le_one hf h)).1.tendsto_atTop_zero
  obtain ⟨c,hc,hg',_⟩ := R (g:=row f) (fun n => hg (3*n+1)) hp ht
  have he : Fades (turnError f) := (D (turn_light hf h)).1.tendsto_atTop_zero
  refine ⟨c,hc,?_⟩
  convert hg'.sub he using 1
  funext n
  unfold turnError
  ring

theorem end_odd (hg : ∀ n, 0≤f n) (hf : Steady f) (h : Light 1 (defect f)) :
    ∃ c : ℝ, 0≤c ∧ Fades (fun n => c-f (2*n+1)) :=
  end_odd_of end_total shade_pair shade_triple end_constant hg hf h

end
end Coverage.Shade
