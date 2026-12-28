import Coverage.ShadeLift
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem shade_move_of (A : type_of% @shade_odd) (B : type_of% @shade_lift)
    (P : type_of% @shade_space) :
    ∀ {s : ℝ} {f : ℕ → ℝ}, 0<s → s<1 → (∀ i, 0≤f i) → Steady f →
      (Light s (defect f) ↔ ∃ c : ℝ, Light s (fun n => c-f n)) := by
  intro s f hs hu hp hf
  constructor
  · intro hd
    obtain ⟨c,_,_,_,ho,_⟩ := A hs.le hu hp hf hd
    exact ⟨c,B hs hf ho⟩
  rintro ⟨c,hc⟩
  have a := P hs.le hc (by decide : 1<3)
  have b := P hs.le hc (by decide : 2<3)
  convert b.sub a using 1
  funext n
  unfold defect row
  ring

theorem shade_move (hs : 0<s) (hu : s<1) (hp : ∀ i, 0≤f i) (hf : Steady f) :
    Light s (defect f) ↔ ∃ c : ℝ, Light s (fun n => c-f n) :=
  shade_move_of shade_odd shade_lift shade_space hs hu hp hf

end
end Coverage.Shade
