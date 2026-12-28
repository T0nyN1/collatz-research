import Coverage.FlankPass
import Coverage.TorchFork

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section


/-- A negative reference for the two clocks originating at 4d-1 and 4d. -/
structure TailRow (D r c j b k : ℕ) : Prop where
  ticks : j≤3*D+4
  shift : 0<b
  fits : b<2^j
  low : torchRun j b=1
  high : torchRun j (9*b-2)=c
  loWt : torchWt j b+k=3*D+2
  hiWt : torchWt j (9*b-2)+2+k=2*D+3+r

end
end Coverage.GcdAttack.Trio
