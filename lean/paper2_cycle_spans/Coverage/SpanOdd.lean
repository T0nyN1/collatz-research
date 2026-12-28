import Coverage.SpanEven
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem span_odd {n t z : ℕ} {c : ℤ} (hn : 0<n)
    (h : (2:ℤ)^(t+1)*n=↑(3*z:ℕ)+(3*c+2^t)) :
    ∃ y : ℕ, 0<y ∧ y%2=1 ∧ (2:ℤ)^t*y=(z:ℤ)+c ∧ F 1 y=n := by
  push_cast at h
  have h₁ : (2:ℤ)^t*(↑(2*n-1:ℕ))=3*((z:ℤ)+c) := by
    rw [Nat.cast_sub (show 1≤2*n by omega)]
    push_cast
    rw [pow_succ] at h
    linear_combination h
  have hd : (3:ℕ) ∣ 2^t*(2*n-1) := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨(z:ℤ)+c,?_⟩
    rw [Nat.cast_mul,Nat.cast_pow]
    norm_num only [Nat.cast_ofNat]
    exact h₁
  obtain ⟨y,hy⟩ := ((by decide : Nat.Coprime 3 2).pow_right t).dvd_of_dvd_mul_left hd
  refine ⟨y,by omega,by omega,?_,?_⟩
  · rw [hy,Nat.cast_mul] at h₁
    norm_num only [Nat.cast_ofNat] at h₁
    apply Int.eq_of_mul_eq_mul_left (by decide : (3:ℤ)≠0)
    rw [mul_left_comm, h₁]
  · change T y=n
    unfold T;split_ifs <;> omega

end
end Coverage.Direct
