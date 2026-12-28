import Coverage.SpanBasis
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem span_even {x t z : ℕ} {c : ℤ} (q : SpanCan x t z c) :
    SpanCan x (t+1) z c := by
  intro n hn h
  have he : (2:ℤ)^t*(↑(2*n:ℕ))=(z:ℤ)+c := by
    rw [←h,pow_succ]
    push_cast
    ring
  apply (q (2*n) (by omega) he).back
  refine ⟨0,1,?_⟩
  change n=T (2*n)
  unfold T;split_ifs <;> omega

end
end Coverage.Direct
