import Coverage.TrioRingExit
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Topology.Algebra.InfiniteSum.Real
-- T289 (audit copy): import block pruned; removed: Coverage.LiftUniform
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio Coverage.RayAttack.Large Coverage.RayAttack.Large.Half Shade

def elevenCap : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 9
  | n+3 => 3*elevenCap (n+2)+567*elevenCap n

theorem eleven_cap (n : ℕ) : 1≤elevenCap n ∧ (0<n → 3≤elevenCap n) ∧ elevenCap n≤10^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => decide
    | n+3 =>
      have h₁ := ih n (by omega)
      have h₂ := ih (n+2) (by omega)
      rw [elevenCap]
      rw [pow_add _ n 2] at h₂
      rw [pow_add _ n 3]
      omega

theorem eleven_rate_six (h : ℕ) (hh : 69≤h) :
    (85*10^h)^6≤960*3^(2+13*(h-1)) := by
  induction h,hh using Nat.le_induction with
  | base => decide +kernel
  | succ h hh ih =>
    rw [pow_succ 10 h,←mul_assoc 85,mul_pow,
      show 2+13*(h+1-1)=2+13*(h-1)+13 by omega,pow_add 3 _ 13,←mul_assoc 960]
    exact Nat.mul_le_mul ih (by decide)

theorem eleven_rate_three (h : ℕ) (hh : 7≤h) :
    2*10^28*(85*10^h)<3*3^(2+13*(h-1)) ∧ (85*10^h)^3<3*3^(2+13*(h-1)) := by
  induction h,hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    rw [pow_succ 10 h,←mul_assoc 85,mul_pow,
      show 2+13*(h+1-1)=2+13*(h-1)+13 by omega,pow_add 3 _ 13,←mul_assoc 3,
      ←mul_assoc (2*10^28)]
    omega

end
end Coverage.Direct
