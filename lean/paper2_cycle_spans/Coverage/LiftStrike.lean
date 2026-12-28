import Coverage.RangeFrequent
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

/-- A pair of unit gaps followed by gap three gives the actual short visitor. -/
theorem lift_strike_of (D : type_of% @first_fork)
    {x u v w z : ℕ} (hx : 4≤x) (hu : x≤u) (hw : 2*w≤9*x)
    (h : 2*v=3*u+1) (k : 2*w=3*v+1) (l : 8*z=3*w+1) :
    0<u/2 ∧ u/2<x ∧ F 5 u=F 4 (u/2) ∧ F 4 (u/2)=z := by
  have t₁ : T u=v := by unfold T;split <;> omega
  have t₂ : T v=w := by unfold T;split <;> omega
  have t₃ : T w=4*z := by unfold T;split <;> omega
  have f₁ : F 1 u=v := t₁
  have f₂ : F 2 u=w := by change T (F 1 u)=w; rw [f₁,t₂]
  have f₃ : F 3 u=4*z := by change T (F 2 u)=_; rw [f₂,t₃]
  have h3 : FirstEven u 3 := by
    refine ⟨by omega,?_⟩
    intro i hi
    interval_cases i
    · change u%2=1;omega
    · omega
    · omega
  have hh : F 4 (u/2)=F 5 u := by
    rcases (D (show 1<u by omega) (by omega) h3).2 with g|g
    · exact g.2
    omega
  refine ⟨by omega, by omega,hh.symm,?_⟩
  rw [hh]
  change T (T (F 3 u))=z
  rw [f₃]
  unfold T
  split_ifs <;>omega

theorem lift_strike {x u v w z : ℕ} (hx : 4≤x) (hu : x≤u) (hw : 2*w≤9*x)
    (h : 2*v=3*u+1) (k : 2*w=3*v+1) (l : 8*z=3*w+1) :
    0<u/2 ∧ u/2<x ∧ F 5 u=F 4 (u/2) ∧ F 4 (u/2)=z :=
  lift_strike_of first_fork hx hu hw h k l
end
end Coverage.Direct
