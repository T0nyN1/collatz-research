import Coverage.ClockFlip
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

theorem clock_seed_of (F0 : type_of% @clock_flip) :
    ∀ {d p e m : ℕ}, Odd m → d*p=2^e*m → ∀ x n, weightGap d x p (e+1) n=1 := by
  intro d p e m hm he x n
  obtain ⟨h,g⟩ := F0 hm e (d*n+x)
  unfold weightGap Pay.width
  rw [show d*(n+p)+x=d*n+x+2^e*m by rw [←he];ring,step_count,step_count,h]
  omega

theorem clock_seed (hm : Odd m) (he : d*p=2^e*m) (x n : ℕ) :
    weightGap d x p (e+1) n=1 := clock_seed_of clock_flip hm he x n

end
end Coverage.Shade
