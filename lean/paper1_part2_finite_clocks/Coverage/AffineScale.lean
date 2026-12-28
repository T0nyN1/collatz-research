import Coverage.AffineBound
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t u v r s C H M Q : ℕ}
open Real

theorem affine_increase (hm : 2≤m) (hk : m≤k)
    (hi : 16*(3*m+1)*C*2^m≤3^m) : 16*(3*k+1)*C*2^k≤3^k := by
  induction k, hk using Nat.le_induction with
  | base => exact hi
  | succ k hk ih =>
    rw [pow_succ,pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right 3 ih)
    have hx : (3*(k+1)+1)*2≤(3*k+1)*3 := by omega
    convert Nat.mul_le_mul_right (16*C*2^k) hx using 1 <;> ring

theorem double_scale (hj : 13≤j) : 2*(247+81*j) ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j _ ih =>
    rw [pow_succ]
    linarith only [ih,Nat.zero_le j]

theorem affine_power (h : 2*m≤k) : 2^m*2^k≤3^k := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add (3:ℕ),←mul_assoc,pow_mul,pow_mul (3:ℕ),←mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)

theorem affine_bits (hk : k<2^(j+1)) :
    16*(3*k+1)*(4*k)^80≤2^(247+81*j) := by
  have h1 : 3*k+1≤2^(j+3) := by rw [pow_succ] at hk;rw [pow_add];omega
  have h2 : 4*k≤2^(j+3) := by rw [pow_succ] at hk;rw [pow_add];omega
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 16 h1) (Nat.pow_le_pow_left h2 80)).trans_eq
  rw [show 247+81*j=4+(j+3)+(j+3)*80 by ring,pow_add 2 (4+(j+3)),pow_add _ 4,pow_mul]
  rfl

theorem affine_scale (hk : 29≤k) : 16*(3*k+1)*clockC k*2^k≤3^k := by
  unfold clockC
  split
  · exact affine_increase (by decide) hk (by decide)
  split
  · exact affine_increase (m:=46) (by decide) (by omega) (by decide)
  have hn : k≠0 := by omega
  have hl : 13≤k.log2 := (Nat.le_log2 hn).mpr (by norm_num;omega)
  have hu := (Nat.log2_lt hn).mp (Nat.lt_succ_self k.log2)
  exact (Nat.mul_le_mul_right _ (affine_bits hu)).trans
    (affine_power ((double_scale hl).trans (Nat.log2_self_le hn)))

end
end Coverage.Shade
