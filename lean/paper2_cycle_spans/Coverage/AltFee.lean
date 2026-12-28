import Coverage.AltCompanion
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem alt_fee {x z M u m k : ℕ} (h : AltData x z M u m k) (he : 17*M≤100*m) :
    2^(m-1)*k≤x := by
  have hp : 9^M≤2^m*8^M := by
    apply (Nat.pow_le_pow_iff_left (by decide : 100≠0)).mp
    calc
      (9^M)^100 = ((9:ℕ)^100)^M := by simp only [←pow_mul,mul_comm]
      _ ≤ (2^17*8^100)^M := Nat.pow_le_pow_left (by decide) _
      _ = 2^(17*M)*8^(100*M) := by rw [mul_pow,pow_mul,pow_mul]
      _ ≤ 2^(100*m)*8^(100*M) := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) he)
      _ = (2^m*8^M)^100 := by simp only [mul_pow,←pow_mul,mul_comm]
  have h₁ : 2*4^m*k+7≤2^m*(4*x) := by
    rw [←h.link]
    exact (Nat.mul_le_mul_right u hp).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ h.fee)
  have h₂ : 2*4^m*k=2^m*(4*(2^(m-1)*k)) := by
    have h₃ : (2:ℕ)^m=2*2^(m-1) := by
      rw [←pow_succ',Nat.sub_add_cancel (by have := h.low;omega : 1≤m)]
    calc
      2*4^m*k=2*(2^m*2^m)*k := by rw [←mul_pow];rfl
      _=2^m*(4*(2^(m-1)*k)) := by rw [h₃];ring
  rw [h₂] at h₁
  have := Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ 7).trans h₁) (by positivity)
  omega

end
end Coverage.Direct
