import Coverage.SidAll
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
theorem sid_root_data_of (T0 : type_of% @arc_turn) (C : type_of% @arc_ticks)
    (H0 : type_of% @sid_levels) (L : type_of% @sid_lift) (A : type_of% @sid_all)
    {x p q k : ℕ} (l : ArcLoop x p q) (hk : 0 < k) (ht : SidSpan x p q k) :
    ArcBand p q ∧ 0 < Sep.delta p q ∧ 589824*Sep.delta p q ≤ q ∧
    ∃ y a, SidData p q k y a := by
  obtain ⟨hq,hl,hu,hd,he⟩ := T0 l.bad l.pos l.back l.count
  have hc := C l
  obtain ⟨H,h⟩ := H0 hc (by omega) ht
  have hs := L hc h hk (by omega) (by omega)
  obtain ⟨b,Y,a,d⟩ := A hs hq hl hu
  exact ⟨b,hd,he,Y,a,d⟩

theorem sid_root_data {x p q k : ℕ} (l : ArcLoop x p q) (hk : 0 < k) (ht : SidSpan x p q k) :
    ArcBand p q ∧ 0 < Sep.delta p q ∧ 589824*Sep.delta p q ≤ q ∧
    ∃ y a, SidData p q k y a :=
  sid_root_data_of arc_turn arc_ticks sid_levels sid_lift sid_all l hk ht
end
end Coverage.Direct
