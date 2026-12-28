import Coverage.ClockTax
import Coverage.ShadeRing
-- T307 (public copy): imports added (no longer provided through a pruned import chain)
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

theorem clock_tariff_of (H : type_of% @clock_tax) :
    ∀ {d : ℕ}, Odd d → ∀ k x, (∑ n ∈ range (2^k),evenTax k (d*n+x))=3^k := by
  intro d hd k x
  induction k with
  | zero => simp [evenTax]
  | succ k ih =>
    rw [two_next,sum_range_add,←sum_add_distrib,pow_succ' 3,←ih,mul_sum]
    apply sum_congr rfl
    intro n _
    rw [show d*(2^k+n)+x=d*n+x+2^k*d by ring]
    exact H hd _ _

theorem clock_tariff (hd : Odd d) (k x : ℕ) :
    (∑ n ∈ range (2^k),evenTax k (d*n+x))=3^k :=
  clock_tariff_of clock_tax hd k x

theorem pair_charge (hd : Odd d) (k x p : ℕ) :
    (∑ n ∈ range (2^k),costPair d x p k n)=2*3^k := by
  have he (n : ℕ) : d*(n+p)+x=d*n+(d*p+x) := by ring
  simp only [costPair,he,sum_add_distrib,clock_tariff hd,two_mul]

end
end Coverage.Shade
