import Coverage.FanAt
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

/-- A uniform price bound, with the +1 at the source retained. -/
theorem shift_price_of (V : type_of% @odd_fan_value)
    {R j l k u : ℕ} (hc : 2^(k+l+1)*4^(R+j) < 3^(R+k)) :
    2^k*(2^l*oddFan j (4^R*(2*u)+1)+1) < 3^k*(3^R*u+1) := by
  have hv : oddFan j (4^R*(2*u)+1)+1 ≤ 2*4^j*(4^R*u+1) := by
    have he := V j (4^R*(2*u)+1)
    have hh : 0 < 4^j := by positivity
    linarith only [he,hh]
  have ht : 2^(k+l+1)*4^j < 3^k := by
    rw [pow_add 4,show 2^(k+l+1)*(4^R*4^j)=4^R*(2^(k+l+1)*4^j) by ring,
      pow_add 3] at hc
    by_contra! hn
    exact hc.not_ge (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hn)
  have hw : 2^l*oddFan j (4^R*(2*u)+1)+1 ≤ 2^l*(2*4^j*(4^R*u+1)) := by
    have hl : 0 < 2^l := by positivity
    have hm := Nat.mul_le_mul_left (2^l) hv
    rw [mul_add,mul_one] at hm
    omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_left (2^k) hw)
  have hm := Nat.mul_le_mul_right u hc.le
  rw [pow_add 4,pow_add 3,pow_succ 2,pow_add 2] at hm
  rw [pow_succ 2,pow_add 2] at ht
  linarith only [hm,ht]

theorem shift_price {R j l k u : ℕ} (hc : 2^(k+l+1)*4^(R+j) < 3^(R+k)) :
    2^k*(2^l*oddFan j (4^R*(2*u)+1)+1) < 3^k*(3^R*u+1) :=
  shift_price_of odd_fan_value hc
end
end Coverage.Direct
