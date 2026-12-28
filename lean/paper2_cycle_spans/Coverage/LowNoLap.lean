import Coverage.LowExtrema
import Coverage.LowGapLaw
import Coverage.LowGapImpossible
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem low_no_lap_of (T1 : type_of% @arc_ticks) (T2 : type_of% @arc_turn)
    (E : type_of% @low_extrema) (L : type_of% @low_gap_law)
    (N : type_of% @low_gap_impossible)
    {x z p q : ℕ} (l : ArcLoop z p q) (h : LowBand x z 0 (q-1)) : False := by
  have c := T1 l
  obtain ⟨hq,hp,_,_,_⟩ := T2 l.bad l.pos l.back l.count
  have all (r : ℕ) : x≤arcOdd z r ∧ arcOdd z r<2*x := by
    have hr := Nat.mod_lt r (show 0<q by omega)
    have hv := h (r%q) (by omega)
    rw [Nat.zero_add,c.period.map_mod_nat] at hv
    exact hv
  obtain ⟨i,j,hij,hh⟩ := E l.bad.1 c (by omega) all
  let d := 2*arcOdd z i-arcOdd z j
  have hd : 2*arcOdd z i=arcOdd z j+d := by unfold d;omega
  have hv := L l.bad.1 hd hh q (by omega) le_rfl
  have eq (a : ℕ) : lowLift z a q=2^p*arcOdd z a := by
    unfold lowLift lowLen
    rw [c.jump,c.period a,Nat.add_sub_cancel]
  rw [eq,eq,←Nat.mul_assoc, Nat.mul_comm 2 (2^p),Nat.mul_assoc,hd,Nat.mul_add] at hv
  exact N (p:=p) (q:=q) (d:=d) (by omega) (by omega)

theorem low_no_lap {x z p q : ℕ} (l : ArcLoop z p q) (h : LowBand x z 0 (q-1)) : False :=
  low_no_lap_of arc_ticks arc_turn low_extrema low_gap_law low_gap_impossible l h

end
end Coverage.Direct
