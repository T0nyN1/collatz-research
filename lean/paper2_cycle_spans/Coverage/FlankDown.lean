import Coverage.FlankFar
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem flank_down (n : ℕ) :
    F 2 (3*(4*n+1)-1)=3*(3*n+1)-1 ∧ F 2 (4*n+1)=3*n+1 := by
  change T (T _)=_ ∧ T (T _)=_
  constructor <;> unfold T <;> split_ifs <;> omega

end
end Coverage.Direct
