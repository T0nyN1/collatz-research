import Coverage.SidEdge
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
open Real Finset

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem sid_short_of (E : type_of% @sid_edge) (D : type_of% @arc_brackets) :
    SidTarget 301994 190537 := by
  intro η h
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := D
  norm_num [Sep.delta] at ha hb hc hd
  obtain ⟨e0,f0⟩ := E (j:=3574) (z:=1013086606143679681567566) h (by decide)
    (by norm_num [SidFine,sidAt,sum_range_succ,Nat.factorial])
    (by norm_num [SidFine,sidAt,sum_range_succ,Nat.factorial])
  push_cast at e0 f0
  obtain ⟨e1,f1⟩ := E (j:=342) (z:=1001244922842165548201980) h (by decide)
    (by norm_num [SidFine,sidAt,sum_range_succ,Nat.factorial])
    (by norm_num [SidFine,sidAt,sum_range_succ,Nat.factorial])
  push_cast at e1 f1
  obtain ⟨e2,f2⟩ := E (j:=3236) (z:=1011841683301016895267732) h (by decide)
    (by norm_num [SidFine,sidAt,sum_range_succ,Nat.factorial])
    (by norm_num [SidFine,sidAt,sum_range_succ,Nat.factorial])
  push_cast at e2 f2
  refine ⟨0,3574,342,3236,by decide,by decide,by decide,by decide,?_,?_⟩
  all_goals
    norm_num only [Sep.delta,Nat.cast_ofNat,pow_zero]
    generalize η^3574 = U at e0 f0 ⊢
    generalize η^342 = V at e1 f1 ⊢
    generalize η^3236 = W at e2 f2 ⊢
    linarith only [ha,hb,hc,hd,e0,f0,e1,f1,e2,f2]

theorem sid_short : SidTarget 301994 190537 :=
  sid_short_of sid_edge arc_brackets
end
end Coverage.Direct
