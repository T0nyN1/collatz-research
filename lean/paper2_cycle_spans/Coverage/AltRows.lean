import Coverage.AltLift
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem alt_rows :
    AltWitness 2 1 ∧
    AltWitness 3 2 ∧
    AltWitness 4 3 ∧
    AltWitness 5 3 ∧
    AltWitness 5 5 ∧
    AltWitness 6 5 ∧
    AltWitness 7 6 ∧
    AltWitness 18 17 ∧
    AltWitness 36 35 := by
  refine ⟨⟨1,2,6,15,4,1,?_⟩,
    ⟨2,12,9,87,55,3,?_⟩,
    ⟨2,4,11,215,34,1,?_⟩,
    ⟨2,1,11,1239,49,1,?_⟩,
    ⟨2,4,13,1239,49,1,?_⟩,
    ⟨2,1,13,7383,73,1,?_⟩,
    ⟨3,12,17,3551,79,3,?_⟩,
    ⟨7,12,39,84936128383,2955835,3,?_⟩,
    ⟨13,12,75,752484351182099839599,202516499467,3,?_⟩⟩
  all_goals constructor <;> decide

end
end Coverage.Direct
