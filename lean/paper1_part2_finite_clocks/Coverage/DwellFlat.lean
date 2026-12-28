import Coverage.DwellBits
import Coverage.DwellLift
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem fixed_parity (h : weightGap d x p (t+1) n=weightGap d x p t n) :
    orbit T t (d*n+x)%2=orbit T t (d*(n+p)+x)%2 := by
  unfold weightGap Pay.width at h
  rw [step_count,step_count] at h
  omega

theorem dwell_flat_of (B : type_of% @dwell_bits) :
    ∀ {d x p n j t L : ℕ}, (∀ i ≤ L, weightGap d x p (t+i) n=j) →
    pairCong d x p t L n := by
  intro d x p n j t L he
  apply B
  intro i hi
  rw [←orbit_join,←orbit_join]
  apply fixed_parity
  rw [he i hi.le,Nat.add_assoc,he (i+1) hi]

theorem dwell_flat (he : ∀ i ≤ L, weightGap d x p (t+i) n=j) : pairCong d x p t L n :=
  dwell_flat_of dwell_bits he

end
end Coverage.Shade
