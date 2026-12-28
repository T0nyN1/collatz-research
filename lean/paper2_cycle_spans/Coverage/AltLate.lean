import Coverage.AltMeet
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section


theorem alt_late_of (D : type_of% @alt_meet)
    {x t M u m k : ℕ} (h : AltData x (F t x) M u m k) (hc : AltFree x M m k) :
    ∃ a i j,0<a ∧ a<x ∧ t ≤ i ∧ F i x=F j a := by
  obtain ⟨a,ha,hl,i,j,hij⟩ := D h hc
  exact ⟨a,t+i,j,ha,hl,by omega,by rw [addF,hij]⟩

theorem alt_late {x t M u m k : ℕ} (h : AltData x (F t x) M u m k) (hc : AltFree x M m k) :
    ∃ a i j,0<a ∧ a<x ∧ t ≤ i ∧ F i x=F j a :=
  alt_late_of alt_meet h hc

end
end Coverage.Direct
