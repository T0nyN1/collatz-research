import Coverage.AheadLower
import Mathlib.Analysis.PSeries
import Mathlib.RingTheory.ZMod.UnitsCyclic
-- T307 (public copy): import block pruned; removed: Coverage.ClockNecessary
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

variable {A : ℕ} {c : ℕ → ℕ}

def spanSize (k m : ℕ) := (k/(192*m)).sqrt

theorem span_root (hm : 0<m) (k : ℕ) :
    192*m*(spanSize k m)^2 ≤ k ∧ k<192*m*(spanSize k m+1)^2 ∧
    ∀ u : ℕ, 192*m*u^2≤k → u≤spanSize k m := by
  have hc : 0<192*m := by positivity
  unfold spanSize
  constructor
  · rw [mul_comm (192*m),pow_two]
    exact (Nat.le_div_iff_mul_le hc).mp (Nat.sqrt_le _)
  constructor
  · rw [mul_comm (192*m),pow_two]
    exact (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_sqrt _)
  intro u hu
  rw [mul_comm (192*m),pow_two] at hu
  exact Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le hc).mpr hu)

theorem span_shift (hk : 3*p≤k) : 3^k*p≤4^k := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := (Nat.mul_le_mul_left (3^(3*p)) (Nat.lt_two_pow_self.le : p≤2^p))
  have hu : 3^(3*p)*p≤4^(3*p) := by
    apply h.trans
    rw [pow_mul,pow_mul 4,←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  rw [pow_add,pow_add 4,mul_right_comm]
  exact Nat.mul_le_mul hu (Nat.pow_le_pow_left (by decide) _)

theorem shorter_bound (h : t≤u) (hs : (2^k)^2≤v*(hits (late d x p u) k)^2) :
    (2^k)^2≤v*(hits (late d x p t) k)^2 :=
  hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (hits_bound _ _ (fun _ => late_mono h) k) 2))

end
end Coverage.Shade
