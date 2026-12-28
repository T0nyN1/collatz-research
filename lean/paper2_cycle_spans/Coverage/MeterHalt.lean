import Coverage.MeterDual
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem meter_halt_of (D : type_of% @meter_dual)
    {x v g L : ℕ} (p : Meter x v g L) {w n : ℕ}
    (hn : 0<n) : ¬ FlowAdvance v w n := by
  exact fun h => D (w:=w) p hn hn h

theorem meter_halt {x v g L : ℕ} (p : Meter x v g L) {w n : ℕ}
    (hn : 0<n) : ¬ FlowAdvance v w n :=
  meter_halt_of meter_dual p hn

end
end Coverage.Direct
