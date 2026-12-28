import Coverage.HingeH
import Coverage.HingeZ
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio
set_option maxRecDepth 4096

theorem hinge_branch_of (H : type_of% @hinge_h) (Z : type_of% @hinge_z)
    {x v g L : ℕ} (p : Meter x v g L) :
    Band x L 14 121499 354294 13502 39366 ∧ Band x L 14 40498 118098 13502 39366 := by
  constructor
  · apply H (j:=11) (a:=37924) (b:=110592) p <;> decide
  apply Z (j:=13) (a:=151696) (b:=442368) p <;> decide

theorem hinge_branch {x v g L : ℕ} (p : Meter x v g L) :
    Band x L 14 121499 354294 13502 39366 ∧ Band x L 14 40498 118098 13502 39366 :=
  hinge_branch_of hinge_h hinge_z p

end
end Coverage.Direct
