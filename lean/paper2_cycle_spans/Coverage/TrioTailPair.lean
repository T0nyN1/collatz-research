import Coverage.TrioTailTrace

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section


open Coverage.Guard

theorem tall_trace_of (Arg0 : type_of% @seven_run) (Arg1 : type_of% @climb) {w D f : ℕ} (hw : w+1=8^D*f) :
    F (3*D) (9*w+2)+7=3^(2*D+2)*f ∧ F (3*D) (3*w+2)+1=3^(3*D+1)*f := by
  have hl : 3*w+2+1=2^(3*D)*(3*f) := by
    rw [pow_mul,show (2:ℕ)^3=8 by decide,mul_left_comm,←hw]
    omega
  constructor
  · rw [Arg0 hw,show 2*D+2=2+2*D by omega,pow_add,pow_mul,mul_assoc]
    rfl
  rw [(Arg1 hl).1,pow_succ,mul_assoc]

theorem tall_trace {w D f : ℕ} (hw : w+1=8^D*f) :
    F (3*D) (9*w+2)+7=3^(2*D+2)*f ∧ F (3*D) (3*w+2)+1=3^(3*D+1)*f :=
  tall_trace_of seven_run climb hw

end
end Coverage.GcdAttack.Trio
