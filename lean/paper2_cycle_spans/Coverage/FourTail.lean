import Coverage.ShiftEleven
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

set_option maxHeartbeats 1600000 in
theorem four_tail {b U : ℕ} (h : 16*F 4 b=3^odds 4 b*U+23) :
    U≤b ∧ 3^odds 4 b*(b-U)≤23 ∧ (b=U → odds 4 b=3) := by
  obtain ⟨z,hz,q,rfl⟩ : ∃ z<16, ∃ q : ℕ, b=z+2^4*q :=
    ⟨b%16,by omega,b/16,by norm_num;omega⟩
  obtain ⟨_,hk,hf⟩ := Coverage.shift 4 z q
  change F 4 (z+2^4*q)=F 4 z+3^odds 4 z*q at hf
  rw [hf,hk] at h
  rw [hk]
  interval_cases z <;>
    norm_num [F,orbit_succ',T,odds] at h ⊢ <;> omega
end
end Coverage.Direct
