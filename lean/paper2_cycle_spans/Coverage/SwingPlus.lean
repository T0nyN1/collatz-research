import Coverage.SpanClass
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem swing_plus_of (N : type_of% @Coverage.Guard.climb)
    {m D u q j : ℕ} (h : SevenData m D u q j) :
    SpurAt (3*m) (3^(q+1)*j+1) := by
  have hp : 2≤2^(2*D+1)*u := Nat.mul_le_mul (Nat.le_self_pow (by omega : 2*D+1≠0) 2) h.pos
  have hl : 2^(2*D+1)*u≤2*(m+1) := by
    rw [h.rise,pow_succ',pow_mul,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
  let a := 2^(2*D+1)*u-1
  have ha : a+1=2^(2*D+1)*u := by unfold a;omega
  have he := (N ha).1
  rw [pow_succ',pow_mul,show (3:ℕ)^2=9 by decide,mul_assoc,h.land] at he
  have hf : F (2*D+1) a=4^q*(6*j)+2 := by
    rw [mul_left_comm (4^q)]
    rw [mul_assoc 2] at he
    omega
  refine ⟨a,by omega,by have := h.lower;omega,2*D+1+2*q+1,?_⟩
  rw [addF (2*D+1+2*q),addF (2*D+1),hf,alt_plus_two,
    mul_left_comm (3^q),pow_succ' 3,mul_assoc 3]
  change T (6*(3^q*j)+2)=3*(3^q*j)+1
  unfold T;split_ifs <;> omega

theorem swing_plus {m D u q j : ℕ} (h : SevenData m D u q j) :
    SpurAt (3*m) (3^(q+1)*j+1) :=
  swing_plus_of Coverage.Guard.climb h

end
end Coverage.Direct
