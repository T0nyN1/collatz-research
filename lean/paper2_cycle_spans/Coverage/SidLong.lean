import Coverage.SidEdge
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
open Real Finset

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem sid_long_of (E : type_of% @sid_edge) (D : type_of% @arc_brackets) :
    SidTarget 630138897 397573379 := by
  intro η h
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := D
  norm_num [Sep.delta] at ha hb hc hd
  obtain ⟨e0,f0⟩ := E (j:=157701) (z:=1000274980765014928965970) h (by decide)
    (by norm_num [SidFine,sidAt,sum_range_succ,Nat.factorial])
    (by norm_num [SidFine,sidAt,sum_range_succ,Nat.factorial])
  push_cast at e0 f0
  obtain ⟨e1,f1⟩ := E (j:=20978) (z:=1000036574650701816697803) h (by decide)
    (by norm_num [SidFine,sidAt,sum_range_succ,Nat.factorial])
    (by norm_num [SidFine,sidAt,sum_range_succ,Nat.factorial])
  push_cast at e1 f1
  obtain ⟨e2,f2⟩ := E (j:=136728) (z:=1000238406114313112308700) h (by decide)
    (by norm_num [SidFine,sidAt,sum_range_succ,Nat.factorial])
    (by norm_num [SidFine,sidAt,sum_range_succ,Nat.factorial])
  push_cast at e2 f2
  refine ⟨20978,136728,0,157701,by decide,by decide,by decide,by decide,?_,?_⟩
  all_goals
    norm_num only [Sep.delta,Nat.cast_ofNat,pow_zero]
    generalize η^157701 = U at e0 f0 ⊢
    generalize η^20978 = V at e1 f1 ⊢
    generalize η^136728 = W at e2 f2 ⊢
    linarith only [ha,hb,hc,hd,e0,f0,e1,f1,e2,f2]

theorem sid_long : SidTarget 630138897 397573379 :=
  sid_long_of sid_edge arc_brackets
end
end Coverage.Direct
