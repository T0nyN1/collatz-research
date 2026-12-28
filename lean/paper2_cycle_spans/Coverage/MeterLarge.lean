import Coverage.MeterSeed
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem meter_large {x w y : ℕ} (hx : LeastBad x) (s : MeterSide x w y) :
    5≤w ∧ 5≤y ∧ 2<F 1 y := by
  have hw : 5≤w := by
    rcases s with ⟨hg,_⟩|⟨hg,_⟩
    · by_contra! he
      have hs := bad_large ((hg.bad hx.1).along 16)
      interval_cases w <;> revert hs <;> decide
    · exact bad_large (hg.bad hx.1)
  have hy : 5≤y := by rcases s with ⟨_,rfl⟩|⟨_,rfl⟩ <;> omega
  exact ⟨hw,hy,by change 2<T y;unfold T;split_ifs <;> omega⟩

end
end Coverage.Direct
