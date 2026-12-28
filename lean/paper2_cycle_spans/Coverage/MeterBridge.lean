import Coverage.MeterLate
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem meter_bridge_of (R : type_of% @meter_late) (B : type_of% @meter_large)
    {x v g L : ℕ} (p : Meter x v g L) (l w : ℕ)
    (hl : 0<l) : ¬TurnLink v l w := by
  intro h
  have no (z : ℕ) (s : MeterSide x w z) (hh : F (l+1) g=F 1 z) : False := by
    have := R p s hh (B p.least s).2.2
    omega
  rcases h 1 (by decide) with ⟨ha,hb⟩|⟨ha,hb⟩
  · rcases p.side with ⟨hh,rfl⟩|⟨hh,rfl⟩
    · exact no w (Or.inl ⟨hh.trans ⟨_,_,ha⟩,rfl⟩) hb
    · exact no (9*w+2) (Or.inr ⟨hh.trans ⟨_,_,hb⟩,rfl⟩) ha
  rcases p.side with ⟨hh,rfl⟩|⟨hh,rfl⟩
  · exact no (9*w+2) (Or.inr ⟨hh.trans ⟨_,_,ha⟩,rfl⟩) hb
  · exact no w (Or.inl ⟨hh.trans ⟨_,_,hb⟩,rfl⟩) ha

theorem meter_bridge {x v g L : ℕ} (p : Meter x v g L) (l w : ℕ)
    (hl : 0<l) : ¬TurnLink v l w :=
  meter_bridge_of meter_late meter_large p l w hl

end
end Coverage.Direct
