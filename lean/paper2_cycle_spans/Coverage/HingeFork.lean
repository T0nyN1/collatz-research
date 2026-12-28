import Coverage.PivotClose
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem hinge_fork_of (E : type_of% @first_even) (C : type_of% @Guard.climb) (T₀ : type_of% @flow_order_even) (D : type_of% @roll_one_down)
    {y : ℕ} (hy : 9≤y) :
    ∃ i, 2<F i (3*y+2) ∧ (F i (3*y+2)=F i y ∨ F i (3*y+2)=F i (9*y+8)) := by
  obtain ⟨r,hr⟩ := E y
  have hp := T₀ hy hr
  obtain ⟨b,hb⟩ := odd_power _ _ hr.2
  have hu := (C hb).1
  have hh := (C (show 3*y+2+1=2^r*(3*b) by rw [mul_left_comm,←hb];omega)).1
  have hg := (C (show 9*y+8+1=2^r*(9*b) by rw [mul_left_comm,←hb];omega)).1
  rw [mul_left_comm,←hu] at hh hg
  obtain ⟨ha,hz⟩ := D hr.1
  refine ⟨r+2,?_⟩
  rw [addF r 2,addF r 2,addF r 2,show F r (3*y+2)=3*F r y+2 by omega,
    show F r (9*y+8)=9*F r y+8 by omega]
  rw [addF] at hp
  omega

theorem hinge_fork {y : ℕ} (hy : 9≤y) :
    ∃ i, 2<F i (3*y+2) ∧ (F i (3*y+2)=F i y ∨ F i (3*y+2)=F i (9*y+8)) :=
  hinge_fork_of first_even Guard.climb flow_order_even roll_one_down hy

end
end Coverage.Direct
