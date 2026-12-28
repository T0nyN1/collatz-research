import Coverage.EndFixed
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem end_constant_of (F : type_of% @end_fixed) (P : type_of% @shade_primitive)
    (T : type_of% @end_tail) :
    ∀ {g : ℕ → ℝ}, (∀ n, 0≤g n) → Summable (massAt (delta g)) → Fades (gamma3 g) →
      ∃ c : ℝ, 0≤c ∧ Fades (fun n => c-g n) ∧
        ∀ k, massAt (fun n => c-g n) k≤∑' j, massAt (delta g) (j+k) := by
  intro g hg h2 h3
  obtain ⟨h,hp,ht⟩ := F hg h2 h3
  have hc := P h hp ht
  refine ⟨corrected g 0,h 0,?_⟩
  have e : (fun n => corrected g 0-g n)=series (delta g) := by
    funext n
    rw [←hc n,corrected]
    ring
  rw [e]
  exact ⟨(T h2).2,(T h2).1⟩

theorem end_constant (hg : ∀ n, 0≤g n) (h2 : Summable (massAt (delta g))) (h3 : Fades (gamma3 g)) :
    ∃ c : ℝ, 0≤c ∧ Fades (fun n => c-g n) ∧
      ∀ k, massAt (fun n => c-g n) k≤∑' j, massAt (delta g) (j+k) :=
  end_constant_of end_fixed shade_primitive end_tail hg h2 h3

end
end Coverage.Shade
