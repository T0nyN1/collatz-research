import Coverage.MeterLarge
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem meter_order {x v g L : ℕ} (p : Meter x v g L) {w y i j : ℕ}
    (s : MeterSide x w y) (h : F i g=F j y) (hi : i≤L) : i≤j := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
  have hl := p.hit
  rw [hk,addF,h] at hl
  have := p.first s (show F (j+k) y=1 by rw [addF];exact hl)
  omega

end
end Coverage.Direct
