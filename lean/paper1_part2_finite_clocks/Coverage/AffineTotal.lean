import Coverage.AffineFork
import Coverage.ShadeRing
-- T307 (public copy): imports added (no longer provided through a pruned import chain)
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t u v r s C H M Q : ℕ}
open Real

theorem affine_total_of (P : type_of% @affine_fork) :
    ∀ {d : ℕ}, Odd d → ∀ k x,
      (∑ n ∈ range (2^k),clockWeight k (d*n+x))=(8/3:ℝ)^k ∧
      (∑ n ∈ range (2^k),clockFare k (d*n+x))=((8/3:ℝ)^k-2^k)/2 := by
  intro d hd k x
  induction k with
  | zero => simp [clockFare,clockWeight,orbit,odds]
  | succ k ih =>
    have ht (n : ℕ) : d*(2^k+n)+x=d*n+x+2^k*d := by ring
    constructor
    · rw [two_next,sum_range_add,←sum_add_distrib,pow_succ',←ih.1,mul_sum]
      exact sum_congr rfl (fun n _ => by rw [ht];exact (P hd k _).1)
    rw [two_next,sum_range_add,←sum_add_distrib]
    trans ∑ n ∈ range (2^k), (2*clockFare k (d*n+x)+clockWeight k (d*n+x)/3)
    · exact sum_congr rfl (fun n _ => by rw [ht];exact (P hd k _).2)
    rw [sum_add_distrib,←mul_sum,←Finset.sum_div,ih.1,ih.2,pow_succ,pow_succ]
    ring

theorem affine_total (hd : Odd d) (k x : ℕ) :
    (∑ n ∈ range (2^k),clockWeight k (d*n+x))=(8/3:ℝ)^k ∧
    (∑ n ∈ range (2^k),clockFare k (d*n+x))=((8/3:ℝ)^k-2^k)/2 :=
  affine_total_of affine_fork hd k x

end
end Coverage.Shade
