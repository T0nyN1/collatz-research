import Coverage.TrioPeakPath

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- The input is read from the left. Digit r stands for r odd steps and one even step. -/
theorem peak_low_two : PeakRow .low .low 3 11 := by decide

theorem peak_low_six : PeakRow .low .low 19 67201 := by decide

theorem peak_low_three : PeakRow .low .low 24 567969 := by decide

theorem peak_raise : PeakRow .low .high 19 174759 := by decide

theorem peak_back_five : PeakRow .high .low 35 12771697657 := by decide

theorem peak_back_four : PeakRow .high .low 33 7634807163 := by decide

theorem peak_high_three : PeakRow .high .high 18 134011 := by decide

theorem peak_high_four : PeakRow .high .high 26 31588857 := by decide

set_option maxRecDepth 2048 in
theorem peak_low_gate : PeakRow .low .gate 52 2853249635722729 := by decide

theorem peak_high_gate_one : PeakRow .high .gate 33 3467011721 := by decide

theorem peak_high_gate_two : PeakRow .high .gate 34 9831200889 := by decide

theorem peak_high_gate_three : PeakRow .high .gate 36 5729461241 := by decide

end
end Coverage.GcdAttack.Trio

