import Coverage.ShadowVisit

namespace Coverage.RayAttack.Runaway
open Coverage.Direct Coverage.GcdAttack.Trio Collatz InverseBudget InverseOpt
  InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
set_option autoImplicit false
noncomputable section

theorem shadow_loops :
    ShadowLoop 37 ∧ ShadowLoop 55 ∧ ShadowLoop 61 ∧ ShadowLoop 91 := by
  refine ⟨?_,?_,?_,?_⟩ <;> constructor <;> decide

theorem shadow_gates :
    ShadowGate 19 8 7 61 3 10 194181 ∧
    ShadowGate 23 12 1 37 3 16 4971027 ∧ ShadowGate 23 12 1 55 3 16 4971027 ∧
    ShadowGate 25 13 1 55 4 4 1657009 ∧ ShadowGate 25 13 1 61 4 4 1657009 ∧
    ShadowGate 35 18 1 91 6 268 12631563625 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> constructor <;> decide

theorem shadow_alt_nine :
    ShadowLeg 0 16 25 61 3 ∧ ShadowLeg 1 19 23 61 3 ∧ ShadowLeg 2 22 21 61 3 ∧
    ShadowLeg 3 26 37 61 3 ∧ ShadowLeg 4 28 17 61 3 ∧ ShadowLeg 5 32 31 61 3 ∧
    ShadowLeg 6 36 55 61 3 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> constructor <;> decide

theorem shadow_seven_eleven :
    ShadowLeg 0 16 23 55 3 ∧ ShadowLeg 1 19 21 55 3 ∧
    ShadowLeg 2 23 25 37 3 ∧ ShadowLeg 2 23 37 55 3 ∧
    ShadowLeg 3 25 17 55 3 ∧ ShadowLeg 4 29 21 37 3 ∧ ShadowLeg 4 29 31 55 3 ∧
    ShadowLeg 5 33 37 37 3 ∧ ShadowLeg 5 33 55 55 3 ∧
    ShadowLeg 6 35 17 37 3 ∧ ShadowLeg 6 35 25 55 3 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> constructor <;> decide

theorem shadow_seven_twelve :
    ShadowLeg 0 14 17 55 4 ∧ ShadowLeg 1 17 17 61 4 ∧
    ShadowLeg 2 21 31 61 4 ∧ ShadowLeg 3 24 25 55 4 ∧
    ShadowLeg 4 27 23 55 4 ∧ ShadowLeg 4 27 25 61 4 ∧
    ShadowLeg 5 30 21 55 4 ∧ ShadowLeg 5 30 23 61 4 ∧
    ShadowLeg 6 33 21 61 4 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> constructor <;> decide

theorem shadow_seven_seventeen :
    ShadowLeg 0 11 31 91 6 ∧ ShadowLeg 1 15 55 91 6 ∧
    ShadowLeg 2 17 25 91 6 ∧ ShadowLeg 3 20 23 91 6 ∧
    ShadowLeg 4 23 21 91 6 ∧ ShadowLeg 5 27 37 91 6 ∧
    ShadowLeg 6 29 17 91 6 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> constructor <;> decide


end
end Coverage.RayAttack.Runaway

