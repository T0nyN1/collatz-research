import Coverage.TurnLimit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem meter_six_of (S : type_of% @Coverage.shift)
    {x b : ℕ} (hl : 3*(64*b+1)≤x)
    (hh : RollHit x (9*(64*b+1)+2)) :
    ∃ a, 0<a ∧ a<x ∧ ∃ i j,F i x=F j a := by
  by_cases hb : b=0
  · subst b
    exact ⟨1,by decide,by omega,hh.trans (show RollHit (9*(64*0+1)+2) 1
        from ⟨10,0,by decide⟩)⟩
  have he : F 6 (11+2^6*(9*b))=F 6 11+3^odds 6 11*(9*b) := (S _ _ _).2.2
  rw [show F 6 11=5 by decide,show odds 6 11=3 by decide] at he
  have ht : RollHit (9*(64*b+1)+2) (162*b+3) := by
    refine ⟨6,1,?_⟩
    rw [show 9*(64*b+1)+2=11+2^6*(9*b) by ring,he]
    change _=T (162*b+3)
    unfold T;split_ifs <;> omega
  exact ⟨162*b+3,by omega,by omega,hh.trans ht⟩

theorem meter_six {x b : ℕ} (hl : 3*(64*b+1)≤x)
    (hh : RollHit x (9*(64*b+1)+2)) :
    ∃ a, 0<a ∧ a<x ∧ ∃ i j,F i x=F j a :=
  meter_six_of Coverage.shift hl hh

end
end Coverage.Direct
