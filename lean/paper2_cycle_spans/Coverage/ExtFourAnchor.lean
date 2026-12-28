import Coverage.ExtFourRank
import Coverage.FourthAnchorEscape
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.CoprimeAttack.Fourth

set_option exponentiation.threshold 1500
theorem ext_four_anchor_of (D : type_of% @ext_four_data) (H : type_of% @arc_turn)
    (B : type_of% @anchor_bound) (W : type_of% @anchor_width)
    (U : type_of% @width_upper) (T0 : type_of% @track_back)
    {w x p q : ℕ} (hx : ∀ i,w≤arcOdd x i) (hb : ∀ i,arcOdd x i≤4*w)
    (hs0 : ∀ i,arcLen x i≤2) (l : ArcLoop x p q) :
    10^540 < q ∧ 4*10^1211 < w := by
  obtain ⟨y,a,b,h⟩ := D hx hb hs0 l
  obtain ⟨_,_,_,hl,_⟩ := H l.bad l.pos l.back l.count
  have hq := B b hl
  have hm := W b hq
  have hu := U b
  obtain ⟨i,he⟩ := T0 (arc_ticks l) b h (by have := b.band.size;omega : 0<q)
  rw [b.data.base,one_mul] at he
  have hi := hb i
  have hs : (4:ℤ)*(4*10^1211)=2*10^540*(8*10^671) := by decide +kernel
  have ht := Int.mul_lt_mul_of_pos_left
    (show 8*(10:ℤ)^671 < (width q y:ℤ) by omega)
    (show 0 < 2*(10:ℤ)^540 by positivity)
  have hd := mul_le_mul_of_nonneg_right (show 2*(10:ℤ)^540 ≤ 2*(q:ℤ)-1 by omega)
    (Int.natCast_nonneg (width q y))
  exact ⟨hq,by omega⟩

theorem ext_four_anchor {w x p q : ℕ} (hx : ∀ i,w≤arcOdd x i) (hb : ∀ i,arcOdd x i≤4*w)
    (hs0 : ∀ i,arcLen x i≤2)
    (l : ArcLoop x p q) : 10^540 < q ∧ 4*10^1211 < w :=
  ext_four_anchor_of ext_four_data arc_turn anchor_bound anchor_width width_upper track_back hx hb hs0 l


end
end Coverage.Direct
