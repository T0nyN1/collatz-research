import Coverage.ContactUpper
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem contact_odd_of (M : type_of% @meter_large)
    {x v g L : ℕ} (p : Meter x v g L) (hv : v%2=1) :
    Flank x (6*v+2) (6*v+1) (1+L) := by
  have ha : F 1 (6*v+1)=9*v+2 := by change T _=_;unfold T;split <;> omega
  have hb : F 2 (6*v+2)=F 1 v := by
    change T (T _)=T _
    unfold T;split_ifs <;> omega
  have hp := (M p.least p.side).1
  rcases p.side with ⟨h,rfl⟩|⟨h,rfl⟩
  · refine Or.inr ⟨h.trans ⟨0,1,ha.symm⟩,?_⟩
    have hh := p.hit
    cases L with
    | zero => change g=1 at hh;omega
    | succ l =>
      rw [add_comm l,addF] at hh
      rw [show 1+(l+1)=2+l by omega,addF 2,hb,hh]
  exact Or.inl ⟨h.trans ⟨1,2,hb.symm⟩,by rw [addF 1,ha,p.hit]⟩

theorem contact_odd {x v g L : ℕ} (p : Meter x v g L) (hv : v%2=1) :
    Flank x (6*v+2) (6*v+1) (1+L) :=
  contact_odd_of meter_large p hv

end
end Coverage.Direct
