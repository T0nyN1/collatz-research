import Coverage.ExtFourWidth
import Coverage.FourthRank
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.CoprimeAttack.Fourth

theorem ext_four_data_of (T0 : type_of% @arc_turn) (C : type_of% @arc_ticks)
    (L : type_of% @sid_levels) (F0 : type_of% @sid_lift) (R : type_of% @sid_carry)
    (O : type_of% @sid_order) (H0 : type_of% @ext_four_width)
    {w x p q : ℕ} (hx : ∀ i,w≤arcOdd x i) (hb : ∀ i,arcOdd x i≤4*w)
    (hs0 : ∀ i,arcLen x i≤2) (l : ArcLoop x p q) :
    ∃ y a, Board p q y a ∧ Tracks x q y a := by
  obtain ⟨hq,hp,hu,_⟩ := T0 l.bad l.pos l.back l.count
  have hl : q<p := by omega
  have hu' : p<2*q := by omega
  have hs : SidSpan x p q 1 := H0 hx hb l (by omega)
  have c := C l
  obtain ⟨H,h⟩ := L c (by omega) hs
  have d := F0 c h (by omega) hl hu'
  have hd (i : ℕ) (hi : q+arcRank q H i<p) : arcA q H (i+1)≤arcA q H i := by
    have he := (R h hl hu' i).2
    rw [arcDeg,ite_eq_right (by omega)] at he
    have := hs0 i
    exact pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (by omega : arcBit q H (i+1)≤arcBit q H i)
  obtain ⟨b,y,a,ha,hd',hv⟩ := four_rank O d hd hq hp hu
  refine ⟨y,a,⟨b,ha,hd'⟩,?_⟩
  intro i
  refine ⟨arcRank q H i,d.bound i,?_⟩
  rw [(hv i).1,(hv i).2]
  rfl

theorem ext_four_data {w x p q : ℕ} (hx : ∀ i,w≤arcOdd x i) (hb : ∀ i,arcOdd x i≤4*w)
    (hs0 : ∀ i,arcLen x i≤2) (l : ArcLoop x p q) :
    ∃ y a, Board p q y a ∧ Tracks x q y a :=
  ext_four_data_of arc_turn arc_ticks sid_levels sid_lift sid_carry sid_order ext_four_width hx hb hs0 l
end
end Coverage.Direct
