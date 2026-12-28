import Coverage.FourLift
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem four_avoid {R u K : ℕ} (hd : 3^(K+1)∣16*4^R*u+11) :
    u%3=1 ∧ ∀ i w : ℕ, 3^R*u=3^i*w → ¬3∣4^i*w+1 := by
  have hm := Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_pow_self (3:ℕ)
    (show K+1≠0 by omega)) hd)
  rw [Nat.add_mod,Nat.mul_mod (16*4^R),Nat.mul_mod 16,four_pow] at hm
  norm_num at hm
  have hu : u%3=1 := by omega
  refine ⟨hu,?_⟩
  intro i w he hh
  have hw := Nat.mod_eq_zero_of_dvd hh
  rw [Nat.add_mod,Nat.mul_mod (4^i),four_pow] at hw
  norm_num at hw
  rcases le_or_gt R i with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,mul_assoc] at he
    have hq := Nat.eq_of_mul_eq_mul_left (show 0<3^R by positivity) he
    cases d with
    | zero => simp at hq;omega
    | succ d =>
      rw [pow_succ',mul_assoc] at hq
      omega
  obtain ⟨d,heq⟩ := Nat.exists_eq_add_of_le (show i+1≤R by omega)
  rw [heq,show i+1+d=i+(d+1) by omega,pow_add,pow_succ' 3 d,mul_assoc] at he
  have hq := Nat.eq_of_mul_eq_mul_left (show 0<3^i by positivity) he
  rw [mul_assoc] at hq
  omega
end
end Coverage.Direct
