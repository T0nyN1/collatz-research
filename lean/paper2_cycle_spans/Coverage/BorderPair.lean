import Coverage.BorderTwelve
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem border_pair {a d z : ℕ} (hb : a+1=4*d) (hd : d%6=3) (he : 2*z=3*d+1) :
    F 3 a=3*z-2 ∧ F 3 (a+1)=z ∧ 5≤z ∧ z%3=2 := by
  have hy : F 3 a=3*z-2 := by
    change T (T (T _))=_
    unfold T;split_ifs <;> omega
  have hz : F 3 (a+1)=z := by
    change T (T (T _))=_
    unfold T;split_ifs <;> omega
  exact ⟨hy,hz,by omega,by omega⟩

end
end Coverage.Direct
