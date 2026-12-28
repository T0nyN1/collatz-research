import Coverage.ClockSupport
import Coverage.ClockSpill
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

theorem split_count (d x p k : ℕ) :
    hits (skewed d x p k) k ≤ hits (late d x p k) k+hits (spilled d x p k) k := by
  unfold hits
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro n hn
  obtain ⟨h,hs⟩ := mem_filter.mp hn
  by_cases he : late d x p k n
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h,he⟩))
  exact mem_union.mpr (.inr (mem_filter.mpr ⟨h,hs,he⟩))

theorem subtract_sq {a b c v : ℕ} (h : a≤v*(b+c)^2) (he : 4*v*c^2≤a) :
    a≤4*v*b^2 := by
  have hs : (b+c)^2≤2*(b^2+c^2) := by
    exact_mod_cast (show ((b:ℤ)+c)^2≤2*(b^2+(c:ℤ)^2) by
      nlinarith [sq_nonneg ((b:ℤ)-c)])
  have ht := h.trans (Nat.mul_le_mul_left _ hs)
  linarith only [ht,he]

theorem clock_subtract (h : (2^k)^2 ≤ (3*k+1)*(hits (skewed d x p k) k)^2)
    (he : 4*(3*k+1)*(hits (spilled d x p k) k)^2 ≤ 4^k) :
    (2^k)^2 ≤ 4*(3*k+1)*(hits (late d x p k) k)^2 := by
  have hz : (4:ℕ)^k=(2^k)^2 := by rw [←pow_mul,mul_comm,pow_mul];rfl
  rw [hz] at he
  exact subtract_sq (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (split_count d x p k) 2))) he

end
end Coverage.Shade
