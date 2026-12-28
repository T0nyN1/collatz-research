import Coverage.DwellInterval
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem dwell_log (ha : a≤r^2) : Nat.log 2 (a+2*r) ≤ 2*r := by
  by_cases hr : r=0
  · subst r
    have h : a=0 := by simpa using ha
    simp [h]
  have ht : a+2*r<2^(2*r) := by
    rw [mul_comm 2 r,pow_mul]
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left
      (show r+1≤2^r from Nat.lt_two_pow_self) 2)
    linarith only [ha]
  exact (Nat.log_lt_of_lt_pow (by omega) ht).le

theorem dwell_sum_of (V : type_of% @dwell_interval) :
    ∀ {a r : ℕ}, a≤r^2 → (∑ i ∈ range (2*r),waitSpan (a+(i+1)))≤10*r := by
  intro a r ha
  have h := V a (2*r)
  have hg := dwell_log ha
  simp only [waitSpan,sum_add_distrib,sum_const,smul_eq_mul,card_range]
  omega

theorem dwell_sum (ha : a≤r^2) :
    (∑ i ∈ range (2*r),waitSpan (a+(i+1)))≤10*r :=
  dwell_sum_of dwell_interval ha

end
end Coverage.Shade
