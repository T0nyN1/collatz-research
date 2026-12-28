import Coverage.TorchJoin
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem torch_seeds : TorchReady 8 ∧ TorchReady 11 ∧ TorchReady 25 ∧ TorchReady 38 := by
  refine ⟨⟨23,4,3,?_⟩,⟨32,3,3,?_⟩,⟨74,43,7,?_⟩,⟨113,116,9,?_⟩⟩ <;>
    constructor <;> decide

end
end Coverage.Direct
