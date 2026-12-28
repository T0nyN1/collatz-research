import Coverage.AheadFare
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem ahead_row (F0 : type_of% @ahead_fare) (A : type_of% @affine_total)
    (hd : Odd d) (k l x : ℕ) :
    (∑ n ∈ range (2^k),clockFare (k+l) (d*n+x))≤(2^l*(8/3:ℝ)^k-2^k)/2 := by
  have h := sum_le_sum (s:=range (2^k)) (fun n _ => F0 k l (d*n+x))
  rw [sum_add_distrib,←mul_sum,(A hd k x).1,(A hd k x).2] at h
  linarith only [h]

theorem ahead_total_of (F0 : type_of% @ahead_fare) (A : type_of% @affine_total) :
    ∀ {d : ℕ}, Odd d → ∀ k l x p,
     (∑ n ∈ range (2^k),farePair d x p (k+l) n)+2^k≤2^l*(8/3:ℝ)^k := by
  intro d hd k l x p
  have he (n : ℕ) : d*(n+p)+x=d*n+(d*p+x) := by ring
  simp only [farePair,he,sum_add_distrib]
  linarith only [ahead_row F0 A hd k l x,ahead_row F0 A hd k l (d*p+x)]

theorem ahead_total (hd : Odd d) (k l x p : ℕ) :
    (∑ n ∈ range (2^k),farePair d x p (k+l) n)+2^k≤2^l*(8/3:ℝ)^k :=
  ahead_total_of ahead_fare affine_total hd k l x p

end
end Coverage.Shade
