import Coverage.AheadSpill
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

theorem ahead_poly (hj : 13≤j) : 4*(327+81*j)≤2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j _ ih =>
    rw [pow_succ]
    linarith only [ih,Nat.zero_le j]

theorem ahead_log (hk : 8192≤k) (hl : l≤k) (hj : k<2^(j+1)) :
    16*(3*k+1)*clockC (k+l) ≤ 2^(327+81*j) := by
  have he : clockC (k+l)=(4*(k+l))^80 := by
    unfold clockC;split_ifs <;> omega
  rw [he]
  have hc : 4*(k+l)≤4*k*2 := by omega
  apply (Nat.mul_le_mul_left (16*(3*k+1)) (Nat.pow_le_pow_left hc 80)).trans
  rw [mul_pow,←mul_assoc,show 327+81*j=247+81*j+80 by omega,pow_add 2 (247+81*j)]
  exact Nat.mul_le_mul_right _ (affine_bits hj)

theorem ahead_scale (hk : 8192≤k) (hm : m≤l) (hl : 28*l≤k) :
    16*(64^m*(3*k+1))*clockC (k+l)*2^l*2^k≤3^k := by
  have hn : k≠0 := by omega
  have hx : 13≤k.log2 := (Nat.le_log2 hn).mpr (by norm_num;omega)
  have hu := (Nat.log2_lt hn).mp (Nat.lt_succ_self k.log2)
  have hg := ahead_log (l:=l) hk (by omega) hu
  have ht := (ahead_poly hx).trans (Nat.log2_self_le hn)
  have ha : 2*(6*m+(327+81*k.log2)+l)≤k := by omega
  apply le_trans _ (affine_power ha)
  apply Nat.mul_le_mul_right
  rw [pow_add,pow_add 2 (6*m),pow_mul 2 6,show (2:ℕ)^6=64 by decide]
  convert Nat.mul_le_mul_right (2^l) (Nat.mul_le_mul_left (64^m) hg) using 1
  ring

end
end Coverage.Shade
