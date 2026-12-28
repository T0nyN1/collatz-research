import Coverage.ClockFlip
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

def waitSpan (j : ℕ) := 3+multiplicity 2 j

theorem dwell_power (hj : 0<j) : ¬(3^j ≡ 1 [MOD 2^waitSpan j]) := by
  intro he
  rcases Nat.even_or_odd j with h|⟨l,rfl⟩
  · have h1 := Nat.multiplicity_pow_two_sub_one (by decide : 1<(3:ℕ))
      (by decide) hj.ne' h
    rw [show multiplicity 2 (3+1:ℕ) = 2 from
      multiplicity_pow_self_of_prime Nat.prime_two.prime 2,
      show multiplicity 2 (3-1:ℕ) = 1 from
      multiplicity_pow_self_of_prime Nat.prime_two.prime 1] at h1
    have ha : 1<3^j := one_lt_pow₀ (by decide) hj.ne'
    have hb := (Nat.modEq_iff_dvd' ha.le).mp he.symm
    have hc := (multiplicity_dvd_iff_le (by omega : 3^j-1≠0)).mp hb
    unfold waitSpan at hc
    omega
  have hc : 3^(2*l+1) ≡ 1 [MOD 4] := he.of_dvd
    (pow_dvd_pow 2 (show 2≤waitSpan (2*l+1) from by unfold waitSpan;omega))
  have hu : 3^(2*l+1) ≡ 3 [MOD 4] := by
    rw [pow_succ,pow_mul]
    simpa using ((show (3:ℕ)^2 ≡ 1 [MOD 4] by decide).pow l).mul_right 3
  exact (by decide : ¬(3 ≡ 1 [MOD 4])) (hu.symm.trans hc)

end
end Coverage.Shade
