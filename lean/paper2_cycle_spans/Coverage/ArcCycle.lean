import Coverage.ArcAll
import Coverage.ArcLimit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem arc_cycle_of (T0 : type_of% @arc_turn) (C : type_of% @arc_ticks)
    (H0 : type_of% @arc_levels) (L : type_of% @arc_lift) (A : type_of% @arc_all)
    (R : type_of% @arc_limit)
    {x p q : ℕ} (l : ArcLoop x p q) (ht : ¬ArcWidePair x p q 16) :
    10^27 < q ∧ 0 < Sep.delta p q ∧ (q:ℝ)^5 * Sep.delta p q ≤ 320 := by
  obtain ⟨hq,hl,hu,_⟩ := T0 l.bad l.pos l.back l.count
  have hc := C l
  obtain ⟨H,h⟩ := H0 hc (by omega) ht
  have hd := L hc h (by omega) (by omega)
  obtain ⟨b,Y,a,d,ha⟩ := A hd hq hl hu
  exact R b d ha

theorem arc_cycle {x p q : ℕ} (l : ArcLoop x p q) (ht : ¬ArcWidePair x p q 16) :
    10^27 < q ∧ 0 < Sep.delta p q ∧ (q:ℝ)^5 * Sep.delta p q ≤ 320 :=
  arc_cycle_of arc_turn arc_ticks arc_levels arc_lift arc_all arc_limit l ht
end
end Coverage.Direct
