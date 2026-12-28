import Coverage.ExtFourRank
import Coverage.FourthPowerEscape
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.CoprimeAttack.Fourth

theorem ext_four_power_of (D : type_of% @ext_four_data) (H : type_of% @arc_turn)
    (B : type_of% @anchor_bound) (W : type_of% @fourth_power_width)
    (U : type_of% @width_upper) (T0 : type_of% @track_back)
    (L : type_of% @width_delta)
    {w x p q : ℕ} (hx : ∀ i,w≤arcOdd x i) (hb : ∀ i,arcOdd x i≤4*w)
    (hs0 : ∀ i,arcLen x i≤2) (l : ArcLoop x p q) :
    q^56 < w^25 ∧ (5*Sep.delta p q)^25*(q:ℝ)^31 < 1 := by
  obtain ⟨y,a,b,h⟩ := D hx hb hs0 l
  obtain ⟨_,_,_,hl,_⟩ := H l.bad l.pos l.back l.count
  have hq : 0 < q := by have := b.band.size;omega
  have hm := W b (B b hl)
  have hu := U b
  obtain ⟨i,he⟩ := T0 (arc_ticks l) b h hq
  rw [b.data.base,one_mul] at he
  have hi := hb i
  have hh := mul_le_mul_of_nonneg_right (show (q:ℤ) ≤ 2*(q:ℤ)-1 by omega)
    (Int.natCast_nonneg (width q y))
  have hc : q*width q y ≤ 4*w := by
    exact_mod_cast (show (q:ℤ)*(width q y:ℤ) ≤ 4*(w:ℤ) by omega)
  exact ⟨power_position hq hm hc,power_log hl hm (L b hl)⟩

theorem ext_four_power {w x p q : ℕ} (hx : ∀ i,w≤arcOdd x i) (hb : ∀ i,arcOdd x i≤4*w)
    (hs0 : ∀ i,arcLen x i≤2) (l : ArcLoop x p q) :
    q^56 < w^25 ∧ (5*Sep.delta p q)^25*(q:ℝ)^31 < 1 :=
  ext_four_power_of ext_four_data arc_turn anchor_bound fourth_power_width
    width_upper track_back width_delta hx hb hs0 l

end
end Coverage.Direct
