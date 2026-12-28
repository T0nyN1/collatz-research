import Coverage.ValeBound
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.Sep

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 4000 in
theorem vale_prefix :
    ∀ i : Fin 120, 24 ≤ i.val →
    640*3650*16206^(i.val+1)*lc (2*(i.val+1)+1)*(50*lc (2*i.val+1))^5 <
      120^(5*i.val) := by
  decide +kernel

set_option exponentiation.threshold 2000 in
theorem vale_geom (k : ℕ) (hk : 120 ≤ k) :
    (640*3650*16206*10*50^5)*(16206*10^6)^k < (120^5)^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ (16206*10^6) k,pow_succ (120^5) k,←mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 16206*10^6)).trans_le
      (Nat.mul_le_mul_left _ (by decide : 16206*10^6 ≤ 120^5))

theorem vale_join_of (B : type_of% @vale_bound) {k : ℕ} (hk : 24 ≤ k) :
    640*3650*16206^(k+1)*valeL (k+1)*(50*valeL k)^5 < 120^(5*k) := by
  by_cases he : k < 120
  · unfold valeL
    rw [lc_spec,lc_spec]
    exact vale_prefix ⟨k,he⟩ hk
  calc
    _ ≤ 640*3650*16206^(k+1)*10^(k+1)*(50*10^k)^5 := by gcongr <;> apply B
    _ = (640*3650*16206*10*50^5)*(16206*10^6)^k := by
      rw [mul_pow,mul_pow,←pow_mul 10 6 k,pow_succ 16206 k,pow_succ 10 k]
      ring
    _ < (120^5)^k := vale_geom k (by omega)
    _ = _ := (pow_mul _ _ _).symm

theorem vale_join {k : ℕ} (hk : 24 ≤ k) :
    640*3650*16206^(k+1)*valeL (k+1)*(50*valeL k)^5 < 120^(5*k) :=
  vale_join_of vale_bound hk
end
end Coverage.Direct
