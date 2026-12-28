import Coverage.ShadeTriple
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

def SingleTone (s : ℝ) (f : ℕ → ℝ) (c : ℝ) :=
  Light s (fun n => c-row f n) ∧ Light s (fun n => c-f (3*n+2)) ∧
  Light s (fun n => c-f (2*n+1)) ∧
    total s (fun n => c-row f n)≤
      (1-rate s)⁻¹*(((2:ℝ)^s+1)/2*total s (defect f))

theorem shade_odd_of (A : type_of% @shade_pair) (B : type_of% @shade_triple)
    (R : type_of% @shade_rigid) :
    ∀ {s : ℝ} {f : ℕ → ℝ}, 0≤s → s<1 → (∀ i, 0≤f i) → Steady f → Light s (defect f) →
      ∃ c : ℝ, 0≤c ∧ SingleTone s f c := by
  intro s f hs hu hp hf hd
  obtain ⟨ha,hb⟩ := A hs hf hd
  obtain ⟨c,hc,hg,he⟩ := R (g:=row f) hs hu (fun n => hp (3*n+1)) ha (B hs hf hd)
  change Light s (fun n => c-row f n) at hg
  refine ⟨c,hc,hg,?_,?_,he.trans (mul_le_mul_of_nonneg_left hb
    (inv_nonneg.mpr (sub_nonneg.mpr (rate_below hu).le)))⟩
  · convert hg.add hd using 1
    funext n
    unfold defect
    ring
  · convert hg.sub (turn_light hf hd) using 1
    funext n
    unfold turnError
    ring

theorem shade_odd (hs : 0≤s) (hu : s<1) (hp : ∀ i, 0≤f i)
    (hf : Steady f) (hd : Light s (defect f)) :
    ∃ c : ℝ, 0≤c ∧ SingleTone s f c :=
  shade_odd_of shade_pair shade_triple shade_rigid hs hu hp hf hd

end
end Coverage.Shade
