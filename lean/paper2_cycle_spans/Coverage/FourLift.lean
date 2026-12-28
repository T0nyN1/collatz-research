import Coverage.ShiftEleven
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem four_pow (R : ℕ) : 4^R%3=1 := by
  rw [Nat.pow_mod]
  norm_num

theorem four_lift (R K N : ℕ) :
    ∃ u>N, (3^R*u)%16=11 ∧ 3^K ∣ 16*4^R*u+11 := by
  induction K with
  | zero =>
    refine ⟨3^(3*R)*11+16*(N+1),by omega,?_,by simp⟩
    have hm : (3^4)^R%16=1 := by rw [Nat.pow_mod];norm_num
    rw [mul_add,←mul_assoc,←pow_add,show R+3*R=4*R by omega,pow_mul,
        mul_left_comm (3^R) 16,Nat.add_mul_mod_self_left,Nat.mul_mod,hm]
  | succ k ih =>
    obtain ⟨v,hv,hb,q,hq⟩ := ih
    let t := 3-q%3
    have ht : (q+t)%3=0 := by unfold t;omega
    refine ⟨v+16*(3^k*t),by omega,?_,?_⟩
    · rw [mul_add,mul_left_comm (3^R) 16,Nat.add_mul_mod_self_left,hb]
    · have hd : 3∣q+256*4^R*t := by
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod,Nat.mul_mod (256*4^R),Nat.mul_mod 256,four_pow R]
        norm_num
        omega
      have he : 16*4^R*(v+16*(3^k*t))+11=3^k*(q+256*4^R*t) := by
        rw [mul_add (3^k),←hq];ring
      rw [he,pow_succ]
      exact Nat.mul_dvd_mul_left _ hd
end
end Coverage.Direct
