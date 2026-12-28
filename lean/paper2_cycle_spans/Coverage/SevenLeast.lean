import Coverage.SevenBound
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem seven_least_of (S : type_of% @seven_short) (T₁ : type_of% @seven_toll) (B : type_of% @seven_bound)
    {x m D u q j : ℕ} (b : RollBase x m) (h : SevenData m D u q j) :
    SevenShape q j ∧ 8192*(3*m+1)+1≤9^D*u ∧ 86≤D := by
  exact ⟨S b h,T₁ b h,B b h⟩

theorem seven_least {x m D u q j : ℕ} (b : RollBase x m) (h : SevenData m D u q j) :
    SevenShape q j ∧ 8192*(3*m+1)+1≤9^D*u ∧ 86≤D :=
  seven_least_of seven_short seven_toll seven_bound b h

end
end Coverage.Direct
