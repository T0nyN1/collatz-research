import Coverage.Separation
import FirstMerge.Lift
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Topology.Algebra.InfiniteSum.Real
-- T307 (public copy): import block pruned; removed: Coverage.ApBudget
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

def weightGap (d x p k n : ℕ) :=
  Pay.width (odds k (d*n+x)) (odds k (d*(n+p)+x))

def moment1 (d x p k : ℕ) := ∑ n ∈ range (2^k), weightGap d x p k n
def moment3 (d x p k : ℕ) := ∑ n ∈ range (2^k), (weightGap d x p k n)^3
def skewed (d x p k n : ℕ) := weightGap d x p k n≠0

theorem clock_flip (hd : Odd d) (k x : ℕ) :
    odds k (x+2^k*d)=odds k x ∧
    orbit T k (x+2^k*d)%2+orbit T k x%2=1 := by
  obtain ⟨he,ho⟩ := FirstMerge.shift k x d
  refine ⟨ho,?_⟩
  unfold F at he
  have ht : Odd (3^odds k x*d) := (show Odd (3:ℕ) by decide).pow.mul hd
  rw [Nat.odd_iff] at ht
  omega

theorem step_count (k x : ℕ) :
    odds (k+1) x=odds k x+orbit T k x%2 := rfl

end
end Coverage.Shade
