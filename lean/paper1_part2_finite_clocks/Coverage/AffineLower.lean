import Coverage.AffineAbsorb
import Coverage.ClockPeel
import Coverage.ClockSubtract
import Coverage.ClockSupport
import Coverage.ShadeMany
import Mathlib.RingTheory.ZMod.UnitsCyclic
-- T307 (public copy): import block pruned; removed: Coverage.ClockLower
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t u v r s C H M Q : ℕ}
open Real

theorem fits_lt (hf : FitsPrice k p) : p<2^k := by
  by_contra! h
  have hp := h.trans (Nat.le_mul_of_pos_left p (lt_of_lt_of_le (by decide) (clockC_low k)))
  have hh : 4^k ≤ (clockC k * p)^2 := by
    convert Nat.pow_le_pow_left hp 2 using 1
    rw [←pow_mul,mul_comm,pow_mul];rfl
  unfold FitsPrice at hf
  have h1 := (Nat.mul_le_mul_right _ (by omega : 2≤64*(3*k+1))).trans hf
  linarith only [hh,h1,show (0:ℕ)<4^k by positivity]

theorem affine_lower_of (S : type_of% @clock_support) (P : type_of% @clock_peel)
    (A : type_of% @affine_absorb) (D : type_of% @clock_subtract) :
    ∀ {d p k : ℕ}, 0<d → 0<p → 29≤k → FitsPrice k p → ∀ x,
    (2^k)^2 ≤ 4*(3*k+1)*(hits (late d x p k) k)^2 := by
  intro d p k hd hp hk hf x
  obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd hp.ne'
  have hu' : 0<u := by rw [Nat.odd_iff] at hu;omega
  have hv : e<k := by
    have hh : 2^e < 2^k := (Nat.le_mul_of_pos_right _ hu').trans_lt (he ▸ fits_lt hf)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp hh
  obtain ⟨a,b,ha,_,hg⟩ := P hd x
  have hw : a*p = 2^e*(a*u) := by rw [he];ring
  have h := D (S ha (ha.mul hu) hw hv b) (A ha hk hf b)
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hits_bound _ _ (hg p k) k) _))

theorem affine_lower (hd : 0<d) (hp : 0<p) (hk : 29≤k) (hf : FitsPrice k p) (x : ℕ) :
    (2^k)^2 ≤ 4*(3*k+1)*(hits (late d x p k) k)^2 :=
  affine_lower_of clock_support clock_peel affine_absorb clock_subtract hd hp hk hf x

end
end Coverage.Shade
