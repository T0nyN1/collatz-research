import Coverage.LowNoRepeat
import Coverage.LowCount
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem low_leave_of (C : type_of% @low_count) (N : type_of% @low_no_repeat)
    {x z m : ℕ} (hz : 0<z) (hb : 1<x ∨ Bad z) (hx : x≤3^m) :
    ∃ i≤2*m+1, arcOdd z i<x ∨ 2*x≤arcOdd z i := by
  by_contra! h
  have hh : LowBand x z 0 (2*m+1) := by
    intro i hi
    rw [Nat.zero_add]
    exact h i hi
  obtain ⟨i,j,hi,hj,he⟩ := C hz hx hh
  exact N hz hb hh hi (by omega : j≤2*m+1) he

theorem low_leave {x z m : ℕ} (hz : 0<z) (hb : 1<x ∨ Bad z) (hx : x≤3^m) :
    ∃ i≤2*m+1, arcOdd z i<x ∨ 2*x≤arcOdd z i :=
  low_leave_of low_count low_no_repeat hz hb hx

theorem low_least_exit_of (L : type_of% @low_leave)
    {x z m : ℕ} (hx : LeastBad x) (hz : Bad z) (hm : x≤3^m) (s : ℕ) :
    ∃ i≤2*m+1, 2*x≤arcOdd (F s z) i := by
  have hb : Bad (F s z) := hz.along s
  obtain ⟨i,hi,ho⟩ := L hb.1 (.inr hb) hm
  exact ⟨i,hi,ho.resolve_left (hx.2 _ (hb.along (arcTick _ i))).not_gt⟩

theorem low_least_exit {x z m : ℕ} (hx : LeastBad x) (hz : Bad z) (hm : x≤3^m) (s : ℕ) :
    ∃ i≤2*m+1, 2*x≤arcOdd (F s z) i :=
  low_least_exit_of low_leave hx hz hm s

end
end Coverage.Direct
