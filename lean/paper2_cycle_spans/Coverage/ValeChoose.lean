import Coverage.ValeJoin
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.Sep

theorem vale_start {q : ℕ} (hq : 10^27 < q) :
    120^24 ≤ 50*valeL 24*q := by
  apply le_trans _ (Nat.mul_le_mul_left _ hq.le)
  rw [valeL,lc_spec]
  decide

theorem vale_choose_of (B : type_of% @vale_bound) (J : type_of% @vale_join)
    {q : ℕ} (hq : 10^27 < q) :
    ∃ n ≥ 25, 50*q*valeL n < 120^n ∧ 640*3650*16206^n*valeL n < q^5 := by
  have hex : ∃ n : ℕ, 25 ≤ n ∧ 50*q*valeL n < 120^n := by
    let n := 50*q+25
    have he : 50*q < 2^n := lt_of_le_of_lt (by unfold n;omega) Nat.lt_two_pow_self
    refine ⟨n,by unfold n;omega,?_⟩
    calc
      _ ≤ 50*q*10^n := Nat.mul_le_mul_left _ (B n)
      _ < 2^n*10^n := Nat.mul_lt_mul_of_pos_right he (by positivity)
      _ ≤ 120^n := by rw [←mul_pow];exact Nat.pow_le_pow_left (by decide) _
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find hex ≠ 0 by have := (Nat.find_spec hex).1;omega)
  have hh := Nat.find_spec hex
  rw [hk] at hh
  have hp : 120^k ≤ 50*valeL k*q := by
    by_cases he : k=24
    · subst k; exact vale_start hq
    have hm := Nat.find_min hex (show k<Nat.find _ by omega)
    rw [mul_right_comm]
    exact le_of_not_gt (fun h => hm ⟨by omega,h⟩)
  refine ⟨k+1,hh.1,hh.2,?_⟩
  have hu := Nat.pow_le_pow_left hp 5
  have hd := J (show 24 ≤ k by omega)
  rw [←pow_mul, mul_comm k 5,mul_pow] at hu
  apply Nat.lt_of_mul_lt_mul_right
  exact hd.trans_le (hu.trans (le_of_eq (mul_comm _ _)))

theorem vale_choose {q : ℕ} (hq : 10^27 < q) :
    ∃ n ≥ 25, 50*q*valeL n < 120^n ∧ 640*3650*16206^n*valeL n < q^5 :=
  vale_choose_of vale_bound vale_join hq
end
end Coverage.Direct
