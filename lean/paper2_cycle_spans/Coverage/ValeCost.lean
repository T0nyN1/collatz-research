import Coverage.ValeDiv
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Nat Finset Coverage.Sep

theorem vale_choose_mul (a b : ℕ) :
    (6*a).choose a * (6*b).choose b ≤ (6*(a+b)).choose (a+b) := by
  rw [Nat.mul_add,Nat.add_choose_eq]
  exact single_le_sum (f:=fun t : ℕ × ℕ => (6*a).choose t.1*(6*b).choose t.2)
    (fun _ _ => Nat.zero_le _) (show (a,b) ∈ antidiagonal (a+b) by simp)

theorem vale_choose_low (m : ℕ) (hm : 4 ≤ m) : 10^m ≤ (6*m).choose m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 8
    · interval_cases m <;> decide
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ m)
    have he := ih k (by omega) (by omega)
    rw [hk,pow_add]
    exact (Nat.mul_le_mul (show 10^4 ≤ (6*4).choose 4 by decide) he).trans
      (vale_choose_mul 4 k)

theorem vale_cost_of (D : type_of% @vale_div) {m : ℕ} (h : 4 ≤ m) :
    10^m*lcmUpto (30*m) ≤ 432^(5*m)*lcmUpto (5*m) := by
  have ht := vale_choose_low m h
  rw [show 6*m=5*m+m by omega] at ht
  have hp : 0 < multi (5*m) := Nat.mul_pos
    (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  rw [mul_comm]
  exact (Nat.mul_le_mul_left (lcmUpto (30*m)) ht).trans
    ((Nat.le_of_dvd (Nat.mul_pos hp (lcmUpto_pos _)) (D m)).trans
      (Nat.mul_le_mul_right _ (multi_bound _)))

theorem vale_cost {m : ℕ} (h : 4 ≤ m) :
    10^m*lcmUpto (30*m) ≤ 432^(5*m)*lcmUpto (5*m) :=
  vale_cost_of vale_div h
end
end Coverage.Direct
