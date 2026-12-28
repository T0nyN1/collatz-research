import Coverage.LeastFork
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
theorem neg_five_run {x u m : ℕ} (h : x + 5 = 8^m*u) :
    F (3*m) x + 5 = 9^m*u := by
  induction m generalizing x u with
  | zero => simpa using h
  | succ m ih =>
    have h₂ : F 3 x + 5 = 8^m*(9*u) := by
      rw [pow_succ',mul_assoc] at h
      rw [show (8:ℕ)^m*(9*u) = 9*(8^m*u) by ring]
      change T (T (T x)) + 5 = _
      unfold T
      split_ifs <;> omega
    rw [show 3*(m+1)=3+3*m by omega,addF,ih h₂,pow_succ]
    ring
end
end Coverage.Direct
