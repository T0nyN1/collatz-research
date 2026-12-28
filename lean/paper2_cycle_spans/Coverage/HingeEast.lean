import Coverage.HingeOther
import Coverage.HingeMove
import Coverage.HingeSplit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio
set_option maxRecDepth 4096

theorem hinge_east_of (M : type_of% @hinge_move) (S : type_of% @hinge_other) (G : type_of% @hinge_gate)
    {x v g L : ℕ} (p : Meter x v g L) :
    Wing x L 2 1133 1152 := by
  refine M (i:=7) (y:=1568078) (u:=1594323) (z:=19361) (v:=19683) ?_ ?_ ?_ ?_
  · decide
  · decide
  · decide
  obtain ⟨a,b⟩ := S p
  intro n
  rw [show 1568078+1594323*n=3*(522692+531441*n)+2 by omega]
  apply G (by omega)
  · exact a n
  rw [show 9*(522692+531441*n)+8=4704236+4782969*n by omega]
  exact b n

theorem hinge_east {x v g L : ℕ} (p : Meter x v g L) :
    Wing x L 2 1133 1152 :=
  hinge_east_of hinge_move hinge_other hinge_gate p

end
end Coverage.Direct
