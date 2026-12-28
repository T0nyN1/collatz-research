import Coverage.AltMeet
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

structure SevenData (m D u q j : ℕ) : Prop where
  steps : 1≤D
  pos : 0<u
  size : 3≤q
  odd : j%2=1
  rise : m+1=8^D*u
  land : 9^D*u=2*4^q*j+1

theorem SevenData.lower {m D u q j : ℕ} (h : SevenData m D u q j) : 7≤m := by
  have ht : 8≤8^D := Nat.pow_le_pow_right (by decide : 0<8) h.steps
  have := Nat.mul_le_mul ht h.pos
  have := h.rise
  omega

theorem SevenData.parity {m D u q j : ℕ} (h : SevenData m D u q j) (n : ℕ) :
    3^n*j%2=1 := by
  induction n with
  | zero => simpa using h.odd
  | succ n ih => rw [pow_succ',mul_assoc];omega

theorem seven_run_of (N : type_of% @neg_five_run)
    {m D u : ℕ} (hm : m+1=8^D*u) :
    F (3*D) (9*m+2)+7=9*(9^D*u) := by
  have h : 6*m+1+5=8^D*(6*u) := by rw [mul_left_comm (8^D),←hm];omega
  have he := N h
  rw [mul_left_comm (9^D)] at he
  have hi : F 1 (6*m+1)=9*m+2 := by
    change T (6*m+1)=_
    unfold T;split <;> omega
  rw [←hi,←addF,Nat.add_comm 1,addF]
  generalize F (3*D) (6*m+1)=a at he ⊢
  change T a+7=_
  unfold T; split <;> omega

theorem seven_run {m D u : ℕ} (hm : m+1=8^D*u) :
    F (3*D) (9*m+2)+7=9*(9^D*u) :=
  seven_run_of neg_five_run hm

end
end Coverage.Direct
