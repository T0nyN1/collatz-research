import Coverage.BlazeTail
import Coverage.Shift
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem pivot_shift_of (S : type_of% @Coverage.shift)
    (h : ℕ) :
    F 10 (1024*h+7)=9*(27*h)+2 ∧ F 10 (1024*h+8)=3*(27*h)+2 := by
  have a : F 10 (7+2^10*h)=F 10 7+3^odds 10 7*h := (S 10 7 h).2.2
  have b : F 10 (8+2^10*h)=F 10 8+3^odds 10 8*h := (S 10 8 h).2.2
  rw [show F 10 7=2 by decide,show odds 10 7=5 by decide] at a
  rw [show F 10 8=2 by decide,show odds 10 8=4 by decide] at b
  rw [add_comm,add_comm (1024*h) 8]
  rw [show (1024:ℕ)=2^10 by decide,a,b]
  omega

theorem pivot_shift (h : ℕ) :
    F 10 (1024*h+7)=9*(27*h)+2 ∧ F 10 (1024*h+8)=3*(27*h)+2 :=
  pivot_shift_of Coverage.shift h

end
end Coverage.Direct
