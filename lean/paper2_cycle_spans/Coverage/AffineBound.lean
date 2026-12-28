import Coverage.AffineDet
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t u v r s C H M Q : ℕ}
open Real

def clockC (k : ℕ) : ℕ := if k<46 then 90 else if k<8192 then 32000 else (4*k)^80

theorem clockC_low (k : ℕ) : 4≤clockC k := by
  unfold clockC
  split_ifs <;> try decide
  exact le_trans (by omega : 4≤4*k) (Nat.le_self_pow (by decide) _)

set_option exponentiation.threshold 25000 in
theorem affine_bound_of (D : type_of% @affine_det) (G : type_of% @Sep.measure) :
    ∀ k, FarSlope k (clockC k) := by
  intro k
  unfold clockC
  split
  · have h : FarSlope 45 90 := D (Q:=53) (M:=84) (H:=470)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact fun u v hv hk => h u v hv (by omega)
  split
  · have h : FarSlope 8191 32000 := D (Q:=15601) (M:=24727) (H:=50000)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact fun u v hv hk => h u v hv (by omega)
  intro u v hv hk
  refine (G (u:=u) hv).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hk) 80

theorem affine_bound (k : ℕ) : FarSlope k (clockC k) :=
  affine_bound_of affine_det Sep.measure k

end
end Coverage.Shade
