import Coverage.ValeCost
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Nat Coverage.Sep

def valeL (n : ℕ) := lcmUpto (2*n+1)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 6000 in
theorem vale_table :
    (∀ i : Fin 70, lc (2*i.val+1) ≤ 10^i.val) ∧
    (∀ j : Fin 75, 7 ≤ j.val → lc (20*j.val+19) ≤ 10^(10*j.val)) := by
  decide +kernel

theorem vale_first {n : ℕ} (hn : n < 750) : valeL n ≤ 10^n := by
  by_cases h : n < 70
  · rw [valeL,lc_spec]
    exact vale_table.1 ⟨n,h⟩
  let j := n/10
  have hj : 7 ≤ j := by unfold j;omega
  have hm : 2*n+1 ≤ 20*j+19 := by unfold j;omega
  unfold valeL
  apply (Nat.le_of_dvd (lcmUpto_pos _) (lcmUpto_dvd_lcmUpto hm)).trans
  rw [lc_spec]
  exact (vale_table.2 ⟨j,by unfold j;omega⟩ hj).trans
    (Nat.pow_le_pow_right (by decide) (by change 10*j ≤ n; unfold j;omega))

set_option exponentiation.threshold 2000 in
theorem vale_exp (m : ℕ) (hm : 50 ≤ m) : 432^(10*m) ≤ 10^(27*m-30) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show 10*(k+1)=10*k+10 by omega,show 27*(k+1)-30=27*k-30+27 by omega,
      pow_add,pow_add]
    exact Nat.mul_le_mul ih (by decide)

theorem vale_large {m k n : ℕ} (hm : 50 ≤ m) (hn : 15*m ≤ n+15) (hk : 2*k ≤ 5*m) :
    432^(5*m)*10^k ≤ 10^(m+n) := by
  apply le_of_pow_le_pow_left₀ (n:=2) (by positivity) (by positivity)
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,show 5*m*2=10*m by omega]
  apply (Nat.mul_le_mul_right _ (vale_exp m hm)).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem vale_bound_of (C : type_of% @vale_cost) (n : ℕ) :
    valeL n ≤ 10^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 750
    · exact vale_first h
    let m := n/15+1
    let k := 5*m/2
    have hm : 50 ≤ m := by unfold m;omega
    have hn : 15*m ≤ n+15 := by unfold m;omega
    have hk : 2*k ≤ 5*m := by unfold k;omega
    have h1 : 2*n+1 ≤ 30*m := by unfold m;omega
    have h2 : 5*m ≤ 2*k+1 := by unfold k;omega
    have h3 : k < n := by omega
    have hb : lcmUpto (5*m) ≤ 10^k :=
      (Nat.le_of_dvd (lcmUpto_pos _) (lcmUpto_dvd_lcmUpto h2)).trans (ih k h3)
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 10^m)
    calc
      _ ≤ 10^m*lcmUpto (30*m) :=
        Nat.mul_le_mul_left _ (Nat.le_of_dvd (lcmUpto_pos _) (lcmUpto_dvd_lcmUpto h1))
      _ ≤ 432^(5*m)*lcmUpto (5*m) := C (by omega)
      _ ≤ 432^(5*m)*10^k := Nat.mul_le_mul_left _ hb
      _ ≤ 10^(m+n) := vale_large hm hn hk
      _ = _ := pow_add _ _ _

theorem vale_bound (n : ℕ) : valeL n ≤ 10^n :=
  vale_bound_of vale_cost n
end
end Coverage.Direct
