import Coverage.ShadeResolve
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem triple_pair (f : ℕ → ℝ) : pairAvg (tripleAvg f)=tripleAvg (pairAvg f) := by
  funext n
  simp only [pairAvg,tripleAvg]
  rw [show 3*(2*n)=6*n by omega,show 3*(2*n+1)=6*n+3 by omega,
    show 2*(3*n)=6*n by omega,show 2*(3*n+1)=6*n+2 by omega,
    show 2*(3*n+2)=6*n+4 by omega]
  ring

theorem triple_light (P : type_of% @shade_space) (hs : 0≤s) (hf : Light s f) :
    Light s (tripleAvg f) := by
  have h := (((P hs hf (by decide : 0<3)).add
    (P hs hf (by decide : 1<3))).add (P hs hf (by decide : 2<3))).scale (1/3)
  convert h using 1
  funext n
  unfold tripleAvg
  ring

theorem shade_correct_of (R : type_of% @shade_resolve) (P : type_of% @shade_space)
    (Z : type_of% @shade_zero) :
    ∀ {s : ℝ} {g : ℕ → ℝ}, 0≤s → s<1 →
      Light s (fun n => pairAvg g n-g n) → Light s (fun n => tripleAvg g n-g n) →
      ∃ h, pairAvg h=h ∧ tripleAvg h=h ∧ Light s (fun n => h n-g n) ∧
        total s (fun n => h n-g n)≤(1-rate s)⁻¹*total s (fun n => pairAvg g n-g n) := by
  intro s g hs hu h2 h3
  let w := series (fun n => pairAvg g n-g n)
  let h := fun n => g n+w n
  obtain ⟨hw,hb,he⟩ := R hs hu h2
  have step : pairAvg h=h := by
    funext n
    have ht : w n=pairAvg g n-g n+pairAvg w n := he n
    unfold pairAvg at ht ⊢
    unfold h
    linarith
  have small : Light s (fun n => tripleAvg h n-h n) := by
    have hm := h3.add ((triple_light P hs hw).sub hw)
    change Light s (fun n => tripleAvg g n-g n+(tripleAvg w n-w n)) at hm
    convert hm using 1
    funext n
    unfold tripleAvg h
    ring
  have st : pairAvg (fun n => tripleAvg h n-h n) = (fun n => tripleAvg h n-h n) := by
    funext n
    calc
      _ = pairAvg (tripleAvg h) n-pairAvg h n := by unfold pairAvg;ring
      _ = tripleAvg h n-h n := by rw [triple_pair,step]
  have hp : tripleAvg h=h := funext fun n => sub_eq_zero.mp (Z hs hu small st n)
  refine ⟨h,step,hp,?_⟩
  rw [show (fun n => h n-g n)=w from funext (fun n => by unfold h;ring)]
  exact ⟨hw,hb⟩

theorem shade_correct (hs : 0≤s) (hu : s<1) (h2 : Light s (fun n => pairAvg g n-g n))
    (h3 : Light s (fun n => tripleAvg g n-g n)) :
    ∃ h, pairAvg h=h ∧ tripleAvg h=h ∧ Light s (fun n => h n-g n) ∧
      total s (fun n => h n-g n)≤(1-rate s)⁻¹*total s (fun n => pairAvg g n-g n) :=
  shade_correct_of shade_resolve shade_space shade_zero hs hu h2 h3

end
end Coverage.Shade
