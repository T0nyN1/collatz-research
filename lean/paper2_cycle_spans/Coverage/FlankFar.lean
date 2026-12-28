import Coverage.TrioRatioMeter
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

def Flank (x a b t : ℕ) : Prop :=
  (RollHit x a ∧ F t b=1) ∨ (RollHit x b ∧ F t a=1)

theorem flank_far {x a b t : ℕ} (hx : LeastBad x) (h : Flank x a b t) :
    ¬RollHit a b := by
  intro ha
  rcases h with ⟨h,e⟩|⟨h,e⟩
  · exact ((h.trans ha).bad hx.1).2 t e
  exact ((h.trans ha.symm).bad hx.1).2 t e

end
end Coverage.Direct
