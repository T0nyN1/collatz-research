import Coverage.ValeCost
namespace Coverage.CoprimeAttack.Trio
open Coverage.Direct Coverage.Sep Nat

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem trio_choose (m : ℕ) (hm : 17 ≤ m) : 13^m ≤ (6*m).choose m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 34
    · interval_cases m <;> decide +kernel
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 17 ≤ m)
    have he := ih k (by omega) (by omega)
    rw [hk,pow_add]
    exact (Nat.mul_le_mul (show 13^17 ≤ (6*17).choose 17 by decide) he).trans
      (vale_choose_mul 17 k)

theorem trio_cost_of (D : type_of% @vale_div) {m : ℕ} (h : 17 ≤ m) :
    13^m*lcmUpto (30*m) ≤ 432^(5*m)*lcmUpto (5*m) := by
  have ht := trio_choose m h
  rw [show 6*m=5*m+m by omega] at ht
  have hp : 0 < multi (5*m) := Nat.mul_pos
    (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  rw [mul_comm]
  exact (Nat.mul_le_mul_left (lcmUpto (30*m)) ht).trans
    ((Nat.le_of_dvd (Nat.mul_pos hp (lcmUpto_pos _)) (D m)).trans
      (Nat.mul_le_mul_right _ (multi_bound _)))

theorem trio_cost {m : ℕ} (h : 17 ≤ m) :
    13^m*lcmUpto (30*m) ≤ 432^(5*m)*lcmUpto (5*m) :=
  trio_cost_of vale_div h

end Coverage.CoprimeAttack.Trio
