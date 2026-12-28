import Coverage.MeterLast
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem peel_run {a : ℕ} (ha : a=1 ∨ a=2) (e : ℕ) :
    F (2*e) a=a ∧ odds (2*e) a=e := by
  have hh : F 2 a=a ∧ odds 2 a=1 := by rcases ha with rfl|rfl <;> decide
  induction e with
  | zero => exact ⟨rfl,rfl⟩
  | succ e ih =>
    rw [Nat.mul_succ,addF,Coverage.odds_join]
    change F 2 (F (2*e) a)=a ∧ odds (2*e) a + odds 2 (F (2*e) a)=e+1
    rw [ih.1,ih.2,hh.1,hh.2]
    exact ⟨rfl,rfl⟩

end
end Coverage.Direct
