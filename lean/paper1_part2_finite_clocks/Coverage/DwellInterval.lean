import Coverage.DwellPower
import Mathlib.Data.Nat.Choose.Factorization
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem val_interval (a b : ℕ) :
    multiplicity 2 a.factorial+(∑ i ∈ range b, multiplicity 2 (a+(i+1))) =
      multiplicity 2 (a+b).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ,←add_assoc,ih,←Nat.add_assoc,Nat.factorial_succ,
      Nat.multiplicity_mul (by omega) (Nat.factorial_pos _).ne']
    rw [add_comm,add_assoc]

theorem dwell_interval (a b : ℕ) :
    (∑ i ∈ range b, multiplicity 2 (a+(i+1))) ≤ b+Nat.log 2 (a+b) := by
  have hc := (Nat.choose_pos (show b≤a+b by omega)).ne'
  have h1 := val_interval a b
  have h2 : multiplicity 2 ((a+b).choose b) ≤ Nat.log 2 (a+b) := by
    rw [←Nat.factorization_def _ Nat.prime_two]
    exact Nat.factorization_choose_le_log
  have h3 := multiplicity_factorial_le 2 b
  rw [←Nat.add_choose_mul_factorial_mul_factorial a b,
    Nat.multiplicity_mul (mul_ne_zero hc (Nat.factorial_pos _).ne') (Nat.factorial_pos _).ne',
    Nat.multiplicity_mul hc (Nat.factorial_pos _).ne'] at h1
  omega

end
end Coverage.Shade
