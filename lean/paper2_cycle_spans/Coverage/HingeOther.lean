import Coverage.HingeH
import Coverage.HingeZ
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio
set_option maxRecDepth 4096

theorem hinge_other_of (H : type_of% @hinge_h) (Z : type_of% @hinge_z)
    {x v g L : ℕ} (p : Meter x v g L) :
    Band x L 15 522692 531441 19361 19683 ∧ Band x L 15 4704236 4782969 19361 19683 := by
  constructor
  · apply H (j:=15) (a:=96684) (b:=98304) p <;> decide
  apply Z (j:=14) (a:=145028) (b:=147456) p <;> decide

theorem hinge_other {x v g L : ℕ} (p : Meter x v g L) :
    Band x L 15 522692 531441 19361 19683 ∧ Band x L 15 4704236 4782969 19361 19683 :=
  hinge_other_of hinge_h hinge_z p

end
end Coverage.Direct
