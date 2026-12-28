import Coverage.MeterOrder
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem meter_late_of (R : type_of% @meter_order)
    {x v g L : ℕ} (p : Meter x v g L) {w y i j : ℕ}
    (s : MeterSide x w y) (h : F i g=F j y) (hy : 2<F j y) : i≤j := by
  apply R p s h
  by_contra! hh
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hh.le
  rw [hk,addF,p.hit] at h
  have := Coverage.one_small k
  change F k 1=1 ∨ F k 1=2 at this
  omega

theorem meter_late {x v g L : ℕ} (p : Meter x v g L) {w y i j : ℕ}
    (s : MeterSide x w y) (h : F i g=F j y) (hy : 2<F j y) : i≤j :=
  meter_late_of meter_order p s h hy

end
end Coverage.Direct
