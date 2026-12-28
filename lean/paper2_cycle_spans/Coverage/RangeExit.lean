import Coverage.RangeLoop
import Coverage.RangeFork
import Coverage.TrioRepeat
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.RayAttack.ShortWindows

theorem range_exit_of (D : type_of% @range_fork) (U : type_of% @trio_repeat)
    (C : type_of% @range_loop)
    {x z h : ℕ} (hx : 1<x) (hh : x≤3^h) (hz : 0<z) (ho : z%2=1) :
    RangeJoin x z (2*(h+2^h)+1) ∨ RangePeak x z (2*(h+2^h)) := by
  by_contra! hn
  obtain ⟨hb,hs⟩ := D hz ho hn.1 hn.2
  obtain ⟨i,j,hi,hj,he⟩ := U hh (fun k _ => (arc_tick_spec hz k).2) hb
    (fun k hk => range_short hz k (hs k hk))
  exact C hx hz ho hi hj hb hs he

theorem range_exit {x z h : ℕ} (hx : 1<x) (hh : x≤3^h) (hz : 0<z) (ho : z%2=1) :
    RangeJoin x z (2*(h+2^h)+1) ∨ RangePeak x z (2*(h+2^h)) :=
  range_exit_of range_fork trio_repeat range_loop hx hh hz ho
end
end Coverage.Direct
