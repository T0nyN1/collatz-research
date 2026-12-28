import Coverage.TrioStop
import Coverage.ThirdSpan
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem third_escape_of (T0 : type_of% @third_span) (D : type_of% @trio_data)
    (S : type_of% @trio_stop) {x : ℕ} (hx : LeastBad x) :
    ∃ i, 3*x≤arcOdd x i := by
  by_contra! hh
  obtain ⟨_,p,q,hp,he,hm,hq,_,_,_,ht⟩ := T0 hx hh
  have l : ArcLoop x p q := ⟨hx.1,hp,he,hq,arc_simple he hm⟩
  obtain ⟨_,_,d⟩ := D hx hh l
  exact S l ht d

theorem third_escape {x : ℕ} (hx : LeastBad x) : ∃ i, 3*x≤arcOdd x i :=
  third_escape_of third_span trio_data trio_stop hx
end
end Coverage.Direct
