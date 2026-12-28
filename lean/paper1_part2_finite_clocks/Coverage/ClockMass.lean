import Coverage.ClockSeed
import Coverage.ClockSum
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

theorem clock_mass_of (C : type_of% @clock_seed) (S : type_of% @clock_sum) :
    ∀ {d p k e m : ℕ}, Odd d → Odd m → d*p=2^e*m → e<k → ∀ x,
      2^k≤moment1 d x p k := by
  intro d p k e m hd hm he hk x
  induction k, hk using Nat.le_induction with
  | base => simp [moment1,C hm he]
  | succ k _ ih =>
    rw [pow_succ']
    exact (Nat.mul_le_mul_left 2 ih).trans (S hd x p k).1

theorem clock_mass (hd : Odd d) (hm : Odd m) (he : d*p=2^e*m) (hk : e<k) (x : ℕ) :
    2^k≤moment1 d x p k := clock_mass_of clock_seed clock_sum hd hm he hk x

end
end Coverage.Shade
