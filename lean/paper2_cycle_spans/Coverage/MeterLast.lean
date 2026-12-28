import Coverage.MeterRoof
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem meter_last_of (S : type_of% @meter_least) (B : type_of% @meter_long) (N : type_of% @meter_halt)
    {x : ℕ} (hx : LeastBad x) :
    ∃ v g L, Meter x v g L ∧ TurnOut v ∧ TurnResidue v ∧
      (∀ {u s : ℕ}, 5≤s → u%2=1 → v≠4^s*u+1) ∧
      (∀ {w n : ℕ}, 0<n → ¬FlowAdvance v w n) ∧
      (∀ {z r e i j}, z%2=1 → RollHit x z → TurnEven (z/2) r e →
        F j (z/2)=F i g → (i≤L ∨ 2<F i g) → i+(r+2)≤j) := by
  obtain ⟨v,g,L,p,ho,hr,_,ht⟩ := S hx
  exact ⟨v,g,L,p,ho,hr,fun hs hu => B p hs hu,fun hn => N p hn,ht⟩

theorem meter_last {x : ℕ} (hx : LeastBad x) :
    ∃ v g L, Meter x v g L ∧ TurnOut v ∧ TurnResidue v ∧
      (∀ {u s : ℕ}, 5≤s → u%2=1 → v≠4^s*u+1) ∧
      (∀ {w n : ℕ}, 0<n → ¬FlowAdvance v w n) ∧
      (∀ {z r e i j}, z%2=1 → RollHit x z → TurnEven (z/2) r e →
        F j (z/2)=F i g → (i≤L ∨ 2<F i g) → i+(r+2)≤j) :=
  meter_last_of meter_least meter_long meter_halt hx

end
end Coverage.Direct
