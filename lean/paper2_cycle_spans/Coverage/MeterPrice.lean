import Coverage.MeterOut
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem meter_price_of (B : type_of% @meter_large)
    {x v g L : ℕ} (p : Meter x v g L) {y k w j : ℕ}
    (s : MeterSide x w (F k y)) (h : F j y=1) : L+k≤j := by
  have hk : k≤j := by
    by_contra! hh
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hh.le
    have hy := (B p.least s).2.1
    rw [hu,addF,h] at hy
    have hf : F u 1=1 ∨ F u 1=2 := Coverage.one_small u
    omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hk
  rw [hu,addF] at h
  have := p.first s h
  omega

theorem meter_price {x v g L : ℕ} (p : Meter x v g L) {y k w j : ℕ}
    (s : MeterSide x w (F k y)) (h : F j y=1) : L+k≤j :=
  meter_price_of meter_large p s h

end
end Coverage.Direct
