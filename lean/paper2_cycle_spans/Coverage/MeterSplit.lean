import Coverage.MeterPrice
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem meter_split_of (G : type_of% @turn_gate) (C : type_of% @meter_price)
    {x v g L : ℕ} (p : Meter x v g L) {n r e j : ℕ}
    (hr : TurnEven n r e) :
    (RollHit x (3*n+2) → F j n=1 → L+(r+2)≤j) ∧
    (RollHit x n → F j (3*n+2)=1 → L+(r+2)≤j) := by
  rcases G hr with ⟨_,he⟩|⟨_,ha,hb⟩
  · constructor
    · intro h ht
      have hi : RollHit x n := h.trans ⟨_,_,he⟩
      exact ((hi.bad p.least.1).2 _ ht).elim
    · intro h ht
      have hi : RollHit x (3*n+2) := h.trans ⟨_,_,he.symm⟩
      exact ((hi.bad p.least.1).2 _ ht).elim
  constructor
  · intro h ht
    have hi : RollHit x (9*(e/4)+2) := h.trans ⟨_,0,ha⟩
    exact C p (w:=e/4) (Or.inl ⟨hi,hb⟩) ht
  · intro h ht
    have hi : RollHit x (e/4) := h.trans ⟨_,0,hb⟩
    exact C p (w:=e/4) (Or.inr ⟨hi,ha⟩) ht

theorem meter_split {x v g L : ℕ} (p : Meter x v g L) {n r e j : ℕ}
    (hr : TurnEven n r e) :
    (RollHit x (3*n+2) → F j n=1 → L+(r+2)≤j) ∧
    (RollHit x n → F j (3*n+2)=1 → L+(r+2)≤j) :=
  meter_split_of turn_gate meter_price p hr

end
end Coverage.Direct
