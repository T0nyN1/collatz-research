import Coverage.RangeWidth
import Coverage.RangeBoard
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem range_stop_of (W : type_of% @range_width) (D : type_of% @range_board)
    (S : type_of% @trio_stop) (T0 : type_of% @arc_turn)
    {w x p q : ℕ} (l : ArcLoop x p q) (h : RangeBound w x) (hs : ∀ i, arcLen x i≤2) :
    False := by
  have := (T0 l.bad l.pos l.back l.count).1
  have ht := W h l (by omega)
  obtain ⟨_,_,d⟩ := D l ht hs
  exact S l ht d

theorem range_stop {w x p q : ℕ} (l : ArcLoop x p q) (h : RangeBound w x)
    (hs : ∀ i, arcLen x i≤2) : False :=
  range_stop_of range_width range_board trio_stop arc_turn l h hs
end
end Coverage.Direct
