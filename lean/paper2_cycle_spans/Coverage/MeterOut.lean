import Coverage.MeterBridge
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem meter_out_of (A : type_of% @meter_bridge) (G : type_of% @turn_gate) (B : type_of% @turn_ban)
    {x v g L : ℕ} (p : Meter x v g L) :
    TurnOut v ∧ TurnResidue v := by
  have hf : ¬RollHit (9*v+2) v := by
    intro h
    have hi : RollHit x g := by
      rcases p.side with ⟨h₁,rfl⟩|⟨h₁,rfl⟩
      · exact h₁.trans h
      · exact h₁.trans h.symm
    exact (hi.bad p.least.1).2 L p.hit
  have hs := A p
  have ht : TurnOut v := by
    refine ⟨hf,hs,?_⟩
    intro k
    constructor <;> intro he
    · obtain ⟨l,u,hl,ha,hb⟩ := (turn_split G he).resolve_left hf
      exact hs l u hl (by
        intro i _;rw [addF l,addF l,ha,hb];exact Or.inl ⟨rfl,rfl⟩)
    · obtain ⟨l,u,hl,ha,hb⟩ := (turn_split G he).resolve_left (fun h => hf h.symm)
      exact hs l u hl (by
        intro i _;rw [addF l,addF l,ha,hb];exact Or.inr ⟨rfl,rfl⟩)
  exact ⟨ht,B ht⟩

theorem meter_out {x v g L : ℕ} (p : Meter x v g L) :
    TurnOut v ∧ TurnResidue v :=
  meter_out_of meter_bridge turn_gate turn_ban p

end
end Coverage.Direct
