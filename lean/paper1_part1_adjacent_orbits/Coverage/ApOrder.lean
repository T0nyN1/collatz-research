import Coverage.ApPick
import Mathlib.RingTheory.ZMod.UnitsCyclic
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}

theorem ap_order (k : ℕ) : orderOf (2 : ZMod (3^(k+1))) = 3^k*2 := by
  have hh := ZMod.orderOf_one_add_mul_prime Nat.prime_three (by decide) 1 (by decide) k
  have ha : orderOf ((2 : ZMod (3^(k+1)))^2)=3^k := by
    convert hh using 2
    push_cast
    ring
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm,pow_mul,←ha]
    exact pow_orderOf_eq_one _
  apply ((show Nat.Coprime 3 2 by decide).pow_left k).mul_dvd_of_dvd_of_dvd
  · rw [←ha]
    exact orderOf_pow_dvd _
  let j := orderOf (2 : ZMod (3^(k+1)))
  have hh' : 2^j ≡ 1 [MOD 3^(k+1)] := by
    rw [←ZMod.natCast_eq_natCast_iff]
    push_cast
    exact pow_orderOf_eq_one _
  have hs : 2^j ≡ 1 [MOD 3] := hh'.of_dvd (dvd_pow_self _ (by omega))
  rw [←ZMod.natCast_eq_natCast_iff] at hs
  push_cast at hs
  have ht : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have hv := orderOf_dvd_of_pow_eq_one hs
  rw [ht] at hv
  exact hv

end
end Coverage.Shade
