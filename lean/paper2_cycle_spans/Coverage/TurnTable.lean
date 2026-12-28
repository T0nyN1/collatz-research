import Coverage.TurnRow
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem turn_table :
    TurnCell 4 14 2 8 ∧
    TurnCell 5 27 3 23 ∧
    TurnCell 6 54 3 23 ∧
    TurnCell 7 55 4 35 ∧
    TurnCell 7 66 3 14 ∧
    TurnCell 7 107 4 68 ∧
    TurnCell 8 25 4 8 ∧
    TurnCell 8 214 4 68 ∧
    TurnCell 8 223 5 212 ∧
    TurnCell 8 243 4 77 ∧
    TurnCell 9 50 4 8 ∧
    TurnCell 9 105 5 50 ∧
    TurnCell 9 258 4 41 ∧
    TurnCell 9 263 5 125 ∧
    TurnCell 9 427 5 203 ∧
    TurnCell 9 486 4 77 ∧
    TurnCell 9 503 5 239 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals constructor <;> decide

end
end Coverage.Direct
