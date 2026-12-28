import Coverage.SevenRun
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem seven_half_of (S : type_of% @seven_run)
    {m D u q j : ℕ} (h : SevenData m D u q j) :
    RollHit (9*m+2) (3^(q+1)*j) := by
  have he : F (3*D) (9*m+2)=4^q*(18*j)+2 := by
    have hl := S h.rise
    rw [h.land,mul_assoc 2] at hl
    rw [mul_left_comm (4^q)]
    omega
  refine ⟨3*D+2*q+2,1,?_⟩
  rw [addF (3*D+2*q),addF (3*D),he,alt_plus_two,
    mul_left_comm (3^q),pow_succ' 3,mul_assoc 3]
  have ho := h.parity q
  change T (T (18*(3^q*j)+2))=T (3*(3^q*j))
  unfold T;split_ifs <;> omega

theorem seven_half {m D u q j : ℕ} (h : SevenData m D u q j) :
    RollHit (9*m+2) (3^(q+1)*j) :=
  seven_half_of seven_run h

end
end Coverage.Direct
