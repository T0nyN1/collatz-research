import Coverage.EndEvery
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem end_full_of (O : type_of% @end_odd) (L : type_of% @end_lift)
    (E : type_of% @end_every) :
    ∀ {f : ℕ → ℝ}, (∀ n, 0≤f n) → Steady f → Light 1 (defect f) →
      ∃ c : ℝ, 0≤c ∧ Tendsto (fullMean (fun n => c-f n)) atTop (𝓝 0) := by
  intro f hg hf hd
  obtain ⟨c,hc,ho⟩ := O hg hf hd
  have he (n : ℕ) : f (2*n)=f n := by
    by_cases hp : 0<n
    · exact hf.1 n hp
    · rw [show n=0 by omega]
  exact ⟨c,hc,E (L (f:=fun n => c-f n) (fun n => by rw [he]) ho)⟩

theorem end_full (hg : ∀ n, 0≤f n) (hf : Steady f) (hd : Light 1 (defect f)) :
    ∃ c : ℝ, 0≤c ∧ Tendsto (fullMean (fun n => c-f n)) atTop (𝓝 0) :=
  end_full_of end_odd end_lift end_every hg hf hd

end
end Coverage.Shade
