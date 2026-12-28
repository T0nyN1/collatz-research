import Coverage.ShadeStop
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem Preserved.steady (hp : Preserved f) : Steady f := by
  constructor
  · intro n _
    rw [←hp (2*n),show T (2*n)=n by unfold T;split <;> omega]
  · intro n
    right
    rw [←hp (2*n+1),show T (2*n+1)=3*n+2 by unfold T;split <;> omega]

theorem shade_equal_of (M : type_of% @shade_move) (S : type_of% @shade_stop) :
    ∀ {f : ℕ → ℝ}, Preserved f →
      (Light high (defect f) ↔ ∀ n, 0<n → f n=f 1) := by
  intro f hp
  constructor
  · intro hd
    let g := fun n => |f n-f 1|
    have hg : Preserved g := fun n => by unfold g;rw [hp]
    have hr : Light high (defect g) := by
      apply hd.cut
      intro n
      simp only [defect,row,g]
      apply abs_sub_le_iff.mpr
      exact ⟨by linarith [abs_sub_le (f (3*n+1)) (f (3*n+2)) (f 1)],
        by
          have he := abs_sub_le (f (3*n+2)) (f (3*n+1)) (f 1)
          rw [abs_sub_comm (f (3*n+2)) (f (3*n+1))] at he
          linarith⟩
    obtain ⟨c,hc⟩ := (M (f:=g) high_pos high_lt (fun n => abs_nonneg _) hg.steady).mp hr
    have hcg : Preserved (fun n => c-g n) := fun n => congrArg (fun v => c-v) (hg n)
    have ha := S hcg hc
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

theorem shade_equal (hp : Preserved f) :
    Light high (defect f) ↔ ∀ n, 0<n → f n=f 1 :=
  shade_equal_of shade_move shade_stop hp

end
end Coverage.Shade
