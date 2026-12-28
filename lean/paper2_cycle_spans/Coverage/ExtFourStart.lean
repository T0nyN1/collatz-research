import Coverage.ExtFourExit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

set_option exponentiation.threshold 1500

theorem ext_four_start_of (E : type_of% @ext_four_exit) {x N : ℕ} (hx : 1<x) (hn : 140^20*x^9≤N^20) :
    (∃ a, 0<a ∧ a<x ∧ ∃ i≤2*N+1, ∃ j≤1, F i x=F j a) ∨
    ∃ i≤2*N, F i x%2=1 ∧ 769*x<256*F i x ∧ (x≤4*10^1211 → 4*x<F i x) := by
  by_cases ho : x%2=1
  · exact E hx hn (by omega) ho
  left
  refine ⟨x/2,by omega,by omega,1,by omega,0,by decide,?_⟩
  change T x=x/2
  unfold T;split <;>omega

theorem ext_four_start {x N : ℕ} (hx : 1<x) (hn : 140^20*x^9≤N^20) :
    (∃ a, 0<a ∧ a<x ∧ ∃ i≤2*N+1, ∃ j≤1, F i x=F j a) ∨
    ∃ i≤2*N, F i x%2=1 ∧ 769*x<256*F i x ∧ (x≤4*10^1211 → 4*x<F i x) :=
  ext_four_start_of ext_four_exit hx hn
end
end Coverage.Direct
