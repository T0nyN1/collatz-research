import Coverage.AheadTotal
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem ahead_spill_of (A : type_of% @ahead_total) (P : type_of% @affine_loss) :
    ∀ {d : ℕ}, Odd d → ∀ k l x p,
    let h : ℝ := hits (spilled d x p (k+l)) k
    h^2≤2*clockC (k+l)*(p*h+2^l*(8/3:ℝ)^k) := by
  intro d hd k l x p
  have hd' : 0<d := by rw [Nat.odd_iff] at hd;omega
  exact (spill_index P hd' k (k+l) x p).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (A hd k l x p)) (by positivity))

theorem ahead_spill (hd : Odd d) (k l x p : ℕ) :
    let h : ℝ := hits (spilled d x p (k+l)) k
    h^2≤2*clockC (k+l)*(p*h+2^l*(8/3:ℝ)^k) :=
  ahead_spill_of ahead_total affine_loss hd k l x p

end
end Coverage.Shade
