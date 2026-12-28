import Coverage.SpanOdd
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem span_next_of (O : type_of% @span_odd)
    {x t z : ℕ} {c : ℤ} (q : SpanCan x t z c) :
    SpanCan x (t+1) (3*z) (3*c+2^t) := by
  intro n hn h
  obtain ⟨y,hy,_,he,ht⟩ := O hn h
  exact (q y hy he).back ⟨0,1,ht.symm⟩

theorem span_next {x t z : ℕ} {c : ℤ} (q : SpanCan x t z c) :
    SpanCan x (t+1) (3*z) (3*c+2^t) :=
  span_next_of span_odd q

end
end Coverage.Direct
