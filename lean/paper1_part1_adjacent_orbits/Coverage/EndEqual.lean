import Coverage.EndPin
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem end_equal_of (M : type_of% @end_full) (S : type_of% @end_pin) :
    ∀ {f : ℕ → ℝ}, BackDensity → Preserved f →
      (Light 1 (defect f) ↔ ∀ n, 0<n → f n=f 1) := by
  intro f D hp
  constructor
  · intro hd
    let g := fun n => |f n-f 1|
    have hg : Preserved g := fun n => by unfold g;rw [hp]
    have hr : Light 1 (defect g) := by
      apply hd.cut
      intro n
      simp only [defect,row,g]
      apply abs_sub_le_iff.mpr
      exact ⟨by linarith [abs_sub_le (f (3*n+1)) (f (3*n+2)) (f 1)],
        by
          have he := abs_sub_le (f (3*n+2)) (f (3*n+1)) (f 1)
          rw [abs_sub_comm (f (3*n+2)) (f (3*n+1))] at he
          linarith⟩
    obtain ⟨c,_,hc⟩ := M (f:=g) (fun n => abs_nonneg _) hg.steady hr
    have hcg : Preserved (fun n => c-g n) := fun n => congrArg (fun v => c-v) (hg n)
    have ha := S D hcg hc
    have e := ha 1 (by decide)
    simp only [g,sub_self,abs_zero,sub_zero] at e
    intro n hn
    have he := ha n hn
    simp only [e,zero_sub,neg_eq_zero,g,abs_eq_zero,sub_eq_zero] at he
    exact he
  intro hc
  have he : defect f=(fun _ => 0) := by
    funext n
    unfold defect row
    rw [hc (3*n+1) (by omega),hc (3*n+2) (by omega),sub_self]
  rw [he]
  unfold Light charge
  simp

theorem end_equal (D : BackDensity) (hp : Preserved f) :
    Light 1 (defect f) ↔ ∀ n, 0<n → f n=f 1 :=
  end_equal_of end_full end_pin D hp

end
end Coverage.Shade
