import Coverage.Protect
import Coverage.StrictGain
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
theorem alternating (R z : ℕ) : F (2*R) (4^R*z+1) = 3^R*z+1 := by
  induction R generalizing z with
  | zero => simp [F]
  | succ R ih =>
    have hh (w : ℕ) : F 2 (4*w+1) = 3*w+1 := by
      change T (T (4*w+1)) = _
      unfold T
      split_ifs <;> omega
    rw [Nat.mul_succ,Nat.add_comm _ 2,addF,pow_succ' 4,mul_assoc,hh,
      mul_left_comm 3 (4^R),ih,pow_succ 3,mul_assoc]

theorem into_double {R j u : ℕ} (hu : 0 < u)
    (hd : 3^j ∣ 4^R*u+1) (hc : 2^(j+1)*4^R < 3^(R+j)) :
    ∃ a, 0 < a ∧ a < 3^R*u ∧ F (j+2*R) a = 2*(3^R*u)+1 := by
  obtain ⟨v,hv⟩ := hd
  have hw : 2^(j+1) < 3^j := by
    rw [pow_add 3 R j, Nat.mul_comm (3^R)] at hc
    by_contra! hn
    exact hc.not_ge (Nat.mul_le_mul hn (Nat.pow_le_pow_left (by decide) _))
  have he : 2^(j+1)*v < 3^R*u + 1 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^j)
    have hm := Nat.mul_lt_mul_of_pos_right hc hu
    rw [mul_left_comm (3^j) _ v, ←hv]
    rw [pow_add 3 R j] at hm
    linarith only [hm,hw]
  have hp : 0 < v := by by_contra! hn; rw [show v=0 by omega,mul_zero] at hv; omega
  let a := 2^(j+1)*v-1
  have ha : a+1=2^j*(2*v) := by
    unfold a
    rw [pow_succ, mul_assoc]
    exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have hh : 0 < 2^j*v := by positivity
  rw [pow_succ',mul_assoc] at he
  refine ⟨a,by rw [mul_left_comm] at ha; omega,by rw [mul_left_comm] at ha; omega,?_⟩
  have hy := (Guard.climb ha).1
  rw [mul_left_comm,←hv] at hy
  rw [addF, show F j a = 4^R*(2*u)+1 by rw [mul_left_comm];omega, alternating, mul_left_comm]
end
end Coverage.Direct
