import Coverage.SpanRoot
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

variable {A : ℕ} {c : ℕ → ℕ}

theorem span_scale (hj : 24≤j) :
    192*j^3≤2^j ∧ 4*j≤29*(j/6) ∧ 64^(j/6)≤2^j := by
  refine ⟨?_,by omega,?_⟩
  · induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      have h := Nat.pow_le_pow_left (by omega : 4*(j+1)≤5*j) 3
      rw [pow_succ 2]
      linarith only [h,ih,Nat.zero_le (j^3)]
  rw [show (64:ℕ)=2^6 by decide,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)

end
end Coverage.Shade
