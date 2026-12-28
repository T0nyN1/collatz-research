import Coverage.TrioRollFloor
import Coverage.TrioRollSeed
import Coverage.TrioRollTower
import Coverage.TrioStackCap
import Coverage.TrioStackPair
import Coverage.TrioStackRow
import InverseBarrier
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
-- T289 (audit copy): import block pruned; removed: Coverage.TrioStackWidth

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- Certificates also cover a short initial phase where the width bound is not sharp. -/
def StackCode (j s p b z : ℕ) : Prop :=
  StackRow j s p b z ∧
    3^(2*j-1)*(3*3^s+0)≤2^(2*j-1)*(8*4^s) ∧
    3^(2*j-1)*(9*3^s+1)≤2^(2*j-1)*(16*4^s)

instance (j s p b z : ℕ) : Decidable (StackCode j s p b z) := by
  unfold StackCode
  infer_instance

theorem stack_code_three : StackCode 1 1 0 6 7 := by decide

theorem stack_code_six : StackCode 2 4 0 44 7 := by decide

theorem stack_code_eight : StackCode 3 6 0 5978 532 := by decide

theorem stack_code_ten : StackCode 4 8 0 98968 4954 := by decide

theorem stack_code_fifteen : StackCode 5 13 0 70469478 31003 := by decide

theorem stack_code_nineteen : StackCode 7 19 2 223917465522 1948120 := by decide

set_option maxRecDepth 3000 in
theorem stack_code_twentyfive : StackCode 8 25 2 835165044993584 15965503 := by decide

theorem StackCode.odd {j s p b c : ℕ} (h : StackCode j s p b c)
    {x w k d n u l : ℕ} (ht : RollTower x w k d) (hx : LeastBad x)
    (hw : w=2*4^(s+n)*u) (hu : u%2=1) (hl : n+p=l+1) :
    ¬RollHit (3^(s+n+1)*u) (3^l*u) := by
  have hd := stack_capacity (ht.odd_capacity hx hw hu) (by omega : s≤s+n) h.2.1
  exact h.1.odd_exclude ht hx (by omega) hw hu hl

theorem StackCode.even {j s p b c : ℕ} (h : StackCode j s p b c)
    {x m w k d n u : ℕ} (ht : RollTower x w k d) (hx : LeastBad x)
    (ha : RollBase x m) (hm : 2^k*d≤3*m+1)
    (hw : w=2*4^(s+n)*(2*u)) (hu : 0<u) :
    ¬RollHit (3^(s+n+3)*u+2) (3^(n+p+1)*u+2) := by
  have hd := stack_capacity (ht.even_capacity ha hm hw hu) (by omega : s≤s+n) h.2.2
  exact h.1.even_exclude ht hx (by omega) hw

end
end Coverage.GcdAttack.Trio

