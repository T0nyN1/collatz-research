import Coverage.ApDouble
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}

theorem two_lifts (ho : Odd d) (x : ℕ) :
    (∃ j, x ≡ 2*j [MOD d]) ∧ (∃ j, x ≡ 2*j+1 [MOD d]) := by
  have hm : x ≡ x+d [MOD d] := by unfold Nat.ModEq;simp
  rw [Nat.odd_iff] at ho
  by_cases he : x%2=0
  · exact ⟨⟨x/2,by rw [show 2*(x/2)=x by omega]⟩,
      ⟨(x+d)/2,by rw [show 2*((x+d)/2)+1=x+d by omega];exact hm⟩⟩
  exact ⟨⟨(x+d)/2,by rw [show 2*((x+d)/2)=x+d by omega];exact hm⟩,
    ⟨x/2,by rw [show 2*(x/2)+1=x by omega]⟩⟩

theorem ap_branches_of (E : type_of% @ap_even) (H : type_of% @ap_half)
    (D : type_of% @ap_double) (R : type_of% @ap_refine) (M : type_of% @ap_move) :
    ∀ {f : ℕ → ℝ} {d x : ℕ}, Preserved f → Odd d → ApGood f d x →
      ApGood f (3*d) (3*x+1) ∧ ApGood f (3*d) (3*x+2) := by
  intro f d x hf ho h
  have double {a : ℕ} (ha : ApGood f (3*d) a) : ApGood f (3*d) (2*a) :=
    by simpa using D hf ((show Odd (3:ℕ) by decide).mul ho) ha 1
  have push {y : ℕ} (hy : ApGood f d y) : ApGood f (3*d) (3*y+1) := by
    obtain ⟨j,hj⟩ := (two_lifts ho y).2
    have hv := R (M hy hj) (by decide : 0<2) 0
    rw [mul_zero,add_zero] at hv
    apply M (double ((E hf hv).2 j rfl))
    rw [show 2*(3*j+2)=3*(2*j+1)+1 by omega]
    exact (hj.symm.mul_left' 3).add_right 1
  refine ⟨push h,?_⟩
  obtain ⟨j,hj⟩ := (two_lifts ho x).1
  apply M (double (push (H hf h hj)))
  rw [show 2*(3*j+1)=3*(2*j)+2 by omega]
  exact (hj.symm.mul_left' 3).add_right 2

theorem ap_branches (hf : Preserved f) (ho : Odd d) (h : ApGood f d x) :
    ApGood f (3*d) (3*x+1) ∧ ApGood f (3*d) (3*x+2) :=
  ap_branches_of ap_even ap_half ap_double ap_refine ap_move hf ho h

end
end Coverage.Shade
