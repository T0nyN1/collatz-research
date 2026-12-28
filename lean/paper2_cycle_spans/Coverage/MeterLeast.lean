import Coverage.MeterFree
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem meter_least_of (S : type_of% @meter_seed) (O : type_of% @meter_out) (A : type_of% @meter_late) (C : type_of% @meter_free)
    {x : ℕ} (hx : LeastBad x) :
    ∃ v g L, Meter x v g L ∧ TurnOut v ∧ TurnResidue v ∧
      (∀ {w y i j}, MeterSide x w y → F i g=F j y → 2<F j y → i≤j) ∧
      (∀ {z r e i j}, z%2=1 → RollHit x z → TurnEven (z/2) r e →
        F j (z/2)=F i g → (i≤L ∨ 2<F i g) → i+(r+2)≤j) := by
  obtain ⟨v,g,L,p⟩ := S hx
  obtain ⟨ha,hb⟩ := O p
  exact ⟨v,g,L,p,ha,hb,fun s h hi => A p s h hi,fun hz h hr he hi => C p hz h hr he hi⟩

theorem meter_least {x : ℕ} (hx : LeastBad x) :
    ∃ v g L, Meter x v g L ∧ TurnOut v ∧ TurnResidue v ∧
      (∀ {w y i j}, MeterSide x w y → F i g=F j y → 2<F j y → i≤j) ∧
      (∀ {z r e i j}, z%2=1 → RollHit x z → TurnEven (z/2) r e →
        F j (z/2)=F i g → (i≤L ∨ 2<F i g) → i+(r+2)≤j) :=
  meter_least_of meter_seed meter_out meter_late meter_free hx

end
end Coverage.Direct
