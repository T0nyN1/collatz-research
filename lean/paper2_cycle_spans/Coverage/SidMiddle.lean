import Coverage.SidEdge
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
open Real Finset

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem sid_middle_of (E : type_of% @sid_edge) (D : type_of% @arc_brackets) :
    SidTarget 17087915 10781274 := by
  intro η h
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := D
  norm_num [Sep.delta] at ha hb hc hd
  obtain ⟨e0,f0⟩ := E (j:=18552) (z:=1001193452502016461843384) h (by decide)
    (by norm_num [SidFine,sidAt,sum_range_succ,Nat.factorial])
    (by norm_num [SidFine,sidAt,sum_range_succ,Nat.factorial])
  push_cast at e0 f0
  obtain ⟨e1,f1⟩ := E (j:=3002) (z:=1000193022517829993992931) h (by decide)
    (by norm_num [SidFine,sidAt,sum_range_succ,Nat.factorial])
    (by norm_num [SidFine,sidAt,sum_range_succ,Nat.factorial])
  push_cast at e1 f1
  obtain ⟨e2,f2⟩ := E (j:=15553) (z:=1001000429984185991094942) h (by decide)
    (by norm_num [SidFine,sidAt,sum_range_succ,Nat.factorial])
    (by norm_num [SidFine,sidAt,sum_range_succ,Nat.factorial])
  push_cast at e2 f2
  refine ⟨0,18552,3002,15553,by decide,by decide,by decide,by decide,?_,?_⟩
  all_goals
    norm_num only [Sep.delta,Nat.cast_ofNat,pow_zero]
    generalize η^18552 = U at e0 f0 ⊢
    generalize η^3002 = V at e1 f1 ⊢
    generalize η^15553 = W at e2 f2 ⊢
    linarith only [ha,hb,hc,hd,e0,f0,e1,f1,e2,f2]

theorem sid_middle : SidTarget 17087915 10781274 :=
  sid_middle_of sid_edge arc_brackets
end
end Coverage.Direct
