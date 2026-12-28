import Coverage.ValeCost
namespace Coverage.CoprimeAttack.Fourth
open Coverage.Direct Coverage.Sep Nat

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem tight_choose (m : ℕ) (hm : 42 ≤ m) : 14^m ≤ (6*m).choose m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 84
    · interval_cases m <;> decide +kernel
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 42 ≤ m)
    have he := ih k (by omega) (by omega)
    rw [hk,pow_add]
    exact (Nat.mul_le_mul (show 14^42 ≤ (6*42).choose 42 by decide +kernel) he).trans
      (vale_choose_mul 42 k)

theorem tight_cost_of (D : type_of% @vale_div) {m : ℕ} (h : 42 ≤ m) :
    14^m*lcmUpto (30*m) ≤ 432^(5*m)*lcmUpto (5*m) := by
  have ht := tight_choose m h
  rw [show 6*m=5*m+m by omega] at ht
  have hp : 0 < multi (5*m) := Nat.mul_pos
    (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  rw [mul_comm]
  exact (Nat.mul_le_mul_left (lcmUpto (30*m)) ht).trans
    ((Nat.le_of_dvd (Nat.mul_pos hp (lcmUpto_pos _)) (D m)).trans
      (Nat.mul_le_mul_right _ (multi_bound _)))

theorem tight_cost {m : ℕ} (h : 42 ≤ m) :
    14^m*lcmUpto (30*m) ≤ 432^(5*m)*lcmUpto (5*m) :=
  tight_cost_of vale_div h

end Coverage.CoprimeAttack.Fourth
