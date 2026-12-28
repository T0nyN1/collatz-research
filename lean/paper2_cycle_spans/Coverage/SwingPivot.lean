import Coverage.SwingFirst
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem swing_pivot_of (P : type_of% @swing_first)
    {x m D u q j : ℕ} (b : Yard x m) (h : SevenData m D u q j)
    {A : ℕ} (he : A=3^(q+1)*j) (hc : A%4=1) :
    A%8=5 ∧ x≤(3*A+1)/8 ∧ RollHit (9*m+2) ((3*A+1)/8) ∧
    SpurAt (3*m) (9*((3*A+1)/8)+2) ∧ SpurAt (3*m) (3*((3*A+1)/8)+2) := by
  have hr : TurnEven (3^(q+1)*j) 1 ((3*A+1)/2) := by
    rw [←he]
    exact ⟨(A+1)/2,by omega,by omega,by omega⟩
  obtain ⟨h₁,h₂,h₃,h₄,a,ha,hg,i,hi⟩ := P b h hr
  rw [←he] at hi
  have hk : ((3*A+1)/2)/4=(3*A+1)/8 := by omega
  rw [hk] at h₂ h₃ h₄
  refine ⟨by omega,h₂,h₃,h₄,a,ha,hg,i+3,?_⟩
  rw [addF i,hi]
  change T (T (T (A+1)))=_
  unfold T;split_ifs <;> omega

theorem swing_pivot {x m D u q j : ℕ} (b : Yard x m) (h : SevenData m D u q j)
    {A : ℕ} (he : A=3^(q+1)*j) (hc : A%4=1) :
    A%8=5 ∧ x≤(3*A+1)/8 ∧ RollHit (9*m+2) ((3*A+1)/8) ∧
    SpurAt (3*m) (9*((3*A+1)/8)+2) ∧ SpurAt (3*m) (3*((3*A+1)/8)+2) :=
  swing_pivot_of swing_first b h he hc

end
end Coverage.Direct
