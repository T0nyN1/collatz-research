import Coverage.AffineRatio
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t u v r s C H M Q : ℕ}
open Real

theorem unequal_nat_gap (h : a≠b) : (1:ℝ)≤|(a:ℝ)-b| := by
  rcases lt_or_gt_of_ne h with h'|h'
  · rw [abs_sub_comm]
    exact le_trans (by linarith only [show (a:ℝ)+1≤b by exact_mod_cast (show a+1≤b by omega)]) (le_abs_self _)
  exact le_trans (by linarith only [show (b:ℝ)+1≤a by exact_mod_cast (show b+1≤a by omega)]) (le_abs_self _)

theorem det_separate (h : Q.Coprime M) (hv : 0<v) (hq : v<Q) (u : ℕ) :
    log 2 ≤ (Q:ℝ)*|Sep.delta u v| + (v:ℝ)*|Sep.delta M Q| := by
  have hne : Q*u≠v*M := by
    intro he
    exact hq.not_ge (Nat.le_of_dvd hv (h.dvd_of_dvd_mul_right ⟨u,he.symm⟩))
  have hl := mul_le_mul_of_nonneg_right (unequal_nat_gap hne)
    (by positivity : (0:ℝ)≤log 2)
  rw [one_mul] at hl
  apply hl.trans
  have he : (↑(Q*u:ℕ)-↑(v*M:ℕ):ℝ)*log 2=(Q:ℝ)*Sep.delta u v-(v:ℝ)*Sep.delta M Q := by
    unfold Sep.delta
    push_cast
    ring
  rw [←abs_of_nonneg (by positivity : (0:ℝ)≤log 2),←abs_mul,he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) Q),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) v)]

theorem affine_det_of (R : type_of% @affine_ratio) :
    ∀ {k C H M Q : ℕ}, Q.Coprime M → k<Q → 0<C → 0<H →
    H*2^M≤(H+1)*3^Q → H*3^Q≤(H+1)*2^M →
    100*(Q*H+C*k)≤69*C*H → FarSlope k C := by
  intro k C H M Q hp hk hc hh hu hl ht u v hv hx
  have hd := det_separate hp hv (hx.trans_lt hk) u
  have hr := R hu hl
  by_contra! ha
  have ho : (69:ℝ)/100 < log 2 := by linarith only [log_two_gt_d9]
  have hz : (69:ℝ)/100 < (Q:ℝ)/C+k/(H:ℝ) := calc
    _ < _ := ho.trans_le hd
    _ ≤ _ := by
      apply add_le_add
      · rw [le_div_iff₀ (by positivity)]
        linarith only [mul_le_mul_of_nonneg_left ha.le (Nat.cast_nonneg (α:=ℝ) Q)]
      rw [le_div_iff₀ (by positivity)]
      have hvk : (v:ℝ)≤k := by exact_mod_cast hx
      linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) v),hvk]
  have ht' : (100:ℝ)*((Q:ℝ)*H+C*(k:ℝ))≤69*C*H := by exact_mod_cast ht
  field_simp at hz
  linarith only [hz,ht']

theorem affine_det (hp : Q.Coprime M) (hk : k<Q) (hc : 0<C) (hh : 0<H)
    (hu : H*2^M≤(H+1)*3^Q) (hl : H*3^Q≤(H+1)*2^M)
    (ht : 100*(Q*H+C*k)≤69*C*H) : FarSlope k C :=
  affine_det_of affine_ratio hp hk hc hh hu hl ht

end
end Coverage.Shade
