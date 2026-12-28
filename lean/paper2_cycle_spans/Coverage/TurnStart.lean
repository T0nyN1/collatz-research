import Coverage.TurnGate
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

structure TurnData (x z D d A : ℕ) : Prop where
  high : 6<z
  fee : z<2*x+5
  rise : z+5=8^D*(2*d)
  land : 9^D*d=4*A+5

theorem turn_start_of (N : type_of% @neg_five_run)
    {x z D d A : ℕ} (h : TurnData x z D d A) :
    0<(z-5)/2 ∧ (z-5)/2<x ∧
    F (3*D+3) z=3*A+2 ∧ F (3*D+2) ((z-5)/2)=A := by
  have ha := h.high
  have hb := h.fee
  have hz := h.rise
  have hp := h.land
  have hc : 8^D*(2*d)=2*(8^D*d) := by rw [mul_left_comm]
  have hl : (z-5)/2+5=8^D*d := by omega
  have h₁ := N hz
  have h₂ := N hl
  rw [mul_left_comm,h.land] at h₁
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [addF]
    change T (T (T (F (3*D) z)))=_
    unfold T;split_ifs <;> omega
  · rw [addF]
    change T (T (F (3*D) ((z-5)/2)))=_
    unfold T;split_ifs <;> omega

theorem turn_start {x z D d A : ℕ} (h : TurnData x z D d A) :
    0<(z-5)/2 ∧ (z-5)/2<x ∧
    F (3*D+3) z=3*A+2 ∧ F (3*D+2) ((z-5)/2)=A :=
  turn_start_of neg_five_run h

end
end Coverage.Direct
