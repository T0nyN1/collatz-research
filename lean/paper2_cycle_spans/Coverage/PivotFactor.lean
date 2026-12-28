import Coverage.PivotShift
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem pivot_factor {q u w d : ℕ} (hq : 3≤q)
    (he : 2*(4^q*u+1)=3*d+1) (hw : 3^q*u+1=2*w+1) :
    ∃ h, w=27*h ∧ ((q=3 ∧ h%3=2) ∨ (3<q ∧ h%3=0)) := by
  rcases hq.eq_or_lt with h|h
  · subst q
    exact ⟨u/2,by norm_num at he hw;omega,Or.inl ⟨rfl,by norm_num at he hw;omega⟩⟩
  have ht : 81∣3^q*u := dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega : 4≤q)) _
  exact ⟨w/27,by omega,Or.inr ⟨h,by omega⟩⟩

end
end Coverage.Direct
