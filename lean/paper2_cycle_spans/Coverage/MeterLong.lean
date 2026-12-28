import Coverage.MeterHalt
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem meter_long_of (O : type_of% @meter_out) (S : type_of% @flow_advance) (M : type_of% @meter_halt)
    {x v g L : ℕ} (p : Meter x v g L) {u s : ℕ}
    (hs : 5≤s) (hu : u%2=1) : v≠4^s*u+1 := by
  intro hv
  obtain ⟨w,n,hn,hb⟩ := S hs hv hu (O p).1.far
  exact M p hn hb

theorem meter_long {x v g L : ℕ} (p : Meter x v g L) {u s : ℕ}
    (hs : 5≤s) (hu : u%2=1) : v≠4^s*u+1 :=
  meter_long_of meter_out flow_advance meter_halt p hs hu

end
end Coverage.Direct
