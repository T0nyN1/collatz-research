import Coverage.SevenLadder
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem seven_rows :
    SevenRow 2 ∧
    SevenRow 3 ∧
    SevenRow 5 ∧
    SevenRow 6 ∧
    SevenRow 8 ∧
    SevenRow 9 ∧
    SevenRow 12 ∧
    SevenRow 14 ∧
    SevenRow 26 ∧
    SevenRow 27 ∧
    SevenRow 29 ∧
    SevenRow 33 := by
  refine ⟨⟨1,6,6,25,7,3,?_⟩,
    ⟨1,2,8,57,4,1,?_⟩,
    ⟨2,6,12,177,7,3,?_⟩,
    ⟨2,3,13,2225,22,3,?_⟩,
    ⟨3,12,19,23913,133,3,?_⟩,
    ⟨4,12,21,395873,4954,3,?_⟩,
    ⟨4,4,27,20318817,3973,1,?_⟩,
    ⟨5,12,31,281877913,31003,3,?_⟩,
    ⟨8,4,55,3340660179974337,15965503,1,?_⟩,
    ⟨10,6,56,25061240648107377,2425369432,3,?_⟩,
    ⟨10,12,61,313291616799819121,1894977790,3,?_⟩,
    ⟨11,4,69,63701697711822529577,13545932314,1,?_⟩⟩
  all_goals constructor <;> decide
end
end Coverage.Direct
