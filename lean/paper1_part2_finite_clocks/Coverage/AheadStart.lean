import Coverage.AheadScale
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem ahead_half (hk : 0<k) (hp : 3^k*p≤4^k) : p^2<2^k := by
  apply Nat.lt_of_mul_lt_mul_left (a:=((3:ℕ)^k)^2)
  rw [←mul_pow]
  apply lt_of_le_of_lt (Nat.pow_le_pow_left hp 2)
  have he (u : ℕ) : (u^k)^2=(u^2)^k := by rw [←pow_mul,mul_comm k,pow_mul]
  rw [he,he 3,←mul_pow]
  exact Nat.pow_lt_pow_left (by decide) hk.ne'

theorem ahead_start (hk : 0<k) (hp : 0<p) (hq : 3^k*p≤4^k)
    (he : 2^e ∣ p) (hl : 192*m*r^2≤k) : e+1+m*(96*r^2)≤k := by
  have hh := lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_of_dvd hp he) 2) (ahead_half hk hq)
  rw [←pow_mul] at hh
  have hx := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp hh
  rw [show 192*m*r^2=2*(m*(96*r^2)) by ring] at hl
  omega

end
end Coverage.Shade
