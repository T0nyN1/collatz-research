import Coverage.MeterLeast
import Coverage.TrioClockTotal
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem meter_dual_of (R : type_of% @meter_late) (B : type_of% @FlowBridge.hit)
    {x v g L : ℕ} (p : Meter x v g L) {w n m : ℕ}
    (hn : 0<n) (hm : 0<m)
    (h : (FlowBridge (9*v+2) (9*w+2) n ∧ FlowBridge v w m) ∨
         (FlowBridge (9*v+2) w n ∧ FlowBridge v (9*w+2) m)) :
    False := by
  have block {y k : ℕ} (s : MeterSide x w y) (hk : 0<k)
      (b : FlowBridge g y k) : False := by
    obtain ⟨i,hi,hl⟩ := b
    have := R p s hi hl
    omega
  rcases p.side with ⟨hg,he⟩|⟨hg,he⟩ <;> rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact block (Or.inl ⟨hg.trans (B a),rfl⟩) hm (he.symm ▸ b)
  · exact block (Or.inr ⟨hg.trans (B a),rfl⟩) hm (he.symm ▸ b)
  · exact block (Or.inr ⟨hg.trans (B b),rfl⟩) hn (he.symm ▸ a)
  · exact block (Or.inl ⟨hg.trans (B b),rfl⟩) hn (he.symm ▸ a)

theorem meter_dual {x v g L : ℕ} (p : Meter x v g L) {w n m : ℕ}
    (hn : 0<n) (hm : 0<m)
    (h : (FlowBridge (9*v+2) (9*w+2) n ∧ FlowBridge v w m) ∨
         (FlowBridge (9*v+2) w n ∧ FlowBridge v (9*w+2) m)) :
    False :=
  meter_dual_of meter_late FlowBridge.hit p hn hm h

end
end Coverage.Direct
