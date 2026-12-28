import Coverage.StopSeed
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem sum_move_period (f : ℕ → ℕ) (hf : ∀ n, f (n+N)=f n) (b : ℕ) :
    (∑ n ∈ range N, f (n+b)) = ∑ n ∈ range N, f n := by
  have hx := sum_range_add f b N
  have hy := sum_range_add f N b
  rw [add_comm b N] at hx
  have hh (n : ℕ) : f (N+n)=f n := by rw [add_comm N,hf]
  simp only [hh] at hy
  simp only [add_comm b] at hx
  omega

theorem stop_period_sum (f : ℕ → ℕ) (hf : ∀ n, f (n+2^t)=f n) (hk : t≤k) (b : ℕ) :
    (∑ n ∈ range (2^k), f (n+b)) = ∑ n ∈ range (2^k), f n :=
  sum_move_period f (binary_period f hf hk) b

end
end Coverage.Shade
