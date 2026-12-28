import Coverage.ShiftEleven
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem four_early {x : ℕ} (hr : x%16=11) :
    16*F 4 x=27*x+23 ∧ (∀ i : ℕ, 1 ≤ i → i ≤ 4 → x < F i x) ∧
      F 5 (2*x+1)=F 4 x := by
  have e1 : 2*F 1 x=3*x+1 := by change 2*T x=_;unfold T;split <;> omega
  have e2 : 4*F 2 x=9*x+5 := by
    change 4*T (F 1 x)=_;unfold T;split <;> omega
  have e3 : 8*F 3 x=9*x+5 := by
    change 8*T (F 2 x)=_;unfold T;split <;> omega
  have e4 : 16*F 4 x=27*x+23 := by
    change 16*T (F 3 x)=_;unfold T;split <;> omega
  refine ⟨e4,?_,?_⟩
  · intro i hi ht
    interval_cases i <;> omega
  · have he : FirstEven x 2 := by
      refine ⟨by omega,?_⟩
      intro i hi
      interval_cases i
      · change x%2=1;omega
      · omega
    rcases (first_fork (by omega) (by omega) he).2 with h|h
    · have := h.1;omega
    exact h.2
end
end Coverage.Direct
