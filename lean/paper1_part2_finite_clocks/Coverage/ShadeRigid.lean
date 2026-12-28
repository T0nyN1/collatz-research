import Coverage.ShadeSign
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem shade_rigid_of (C : type_of% @shade_correct) (S : type_of% @shade_sign)
    (P : type_of% @shade_primitive) :
    ∀ {s : ℝ} {g : ℕ → ℝ}, 0≤s → s<1 → (∀ n, 0≤g n) →
      Light s (fun n => pairAvg g n-g n) → Light s (fun n => tripleAvg g n-g n) →
      ∃ c : ℝ, 0≤c ∧ Light s (fun n => c-g n) ∧
        total s (fun n => c-g n)≤(1-rate s)⁻¹*total s (fun n => pairAvg g n-g n) := by
  intro s g hs hu hg e t
  obtain ⟨h,h2,h3,hl,hb⟩ := C hs hu e t
  have h0 := S hs hu hg h2 hl
  have hh := P h0 h2 h3
  refine ⟨h 0,h0 0,?_⟩
  rw [show (fun n => h 0-g n)=(fun n => h n-g n) from funext (fun n => by rw [hh n])]
  exact ⟨hl,hb⟩

theorem shade_rigid (hs : 0≤s) (hu : s<1) (hg : ∀ n, 0≤g n)
    (e : Light s (fun n => pairAvg g n-g n)) (t : Light s (fun n => tripleAvg g n-g n)) :
    ∃ c : ℝ, 0≤c ∧ Light s (fun n => c-g n) ∧
      total s (fun n => c-g n)≤(1-rate s)⁻¹*total s (fun n => pairAvg g n-g n) :=
  shade_rigid_of shade_correct shade_sign shade_primitive hs hu hg e t

end
end Coverage.Shade
