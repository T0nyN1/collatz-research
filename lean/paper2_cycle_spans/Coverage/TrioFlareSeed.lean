import Coverage.TrioTailSeed

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section


set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem flare_zero : TailRow 87 0 7 265 14920363 23 := by
  constructor <;> decide

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem flare_two : TailRow 118 0 7 356 7861099 27 := by
  constructor <;> decide

end
end Coverage.GcdAttack.Trio

