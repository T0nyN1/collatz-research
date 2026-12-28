import Coverage.MeterSplit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem meter_half_of (S : type_of% @meter_split)
    {x v g L : ℕ} (p : Meter x v g L) {z r e j : ℕ}
    (hz : z%2=1) (h : RollHit x z) (hr : TurnEven (z/2) r e) (hj : F j (z/2)=1) :
    L+(r+2)≤j := by
  have hh : RollHit x (3*(z/2)+2) := h.trans ⟨1,0,by
    change T z=3*(z/2)+2
    unfold T;split_ifs <;> omega⟩
  exact (S p hr).1 hh hj

theorem meter_half {x v g L : ℕ} (p : Meter x v g L) {z r e j : ℕ}
    (hz : z%2=1) (h : RollHit x z) (hr : TurnEven (z/2) r e) (hj : F j (z/2)=1) :
    L+(r+2)≤j :=
  meter_half_of meter_split p hz h hr hj

end
end Coverage.Direct
