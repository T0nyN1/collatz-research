import Coverage.ValeBound
namespace Coverage.CoprimeAttack.Fourth
open Coverage.Direct Coverage.Sep Nat

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 45000 in
set_option exponentiation.threshold 7000 in
theorem tight_table :
    ∀ j : Fin 266, 2000000*(16*j.val+266)*lc (2*(16*j.val+265)+1)*27^(16*j.val+250) <
      250^(16*j.val+250) := by
  decide +kernel

theorem tight_raise {a b s t : ℕ} (h : a*27^s < b*250^s) (ht : s ≤ t) :
    a*27^t < b*250^t := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [pow_add,pow_add,←mul_assoc,←mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < 27^r)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 27 ≤ 250) r))

theorem tight_first {m : ℕ} (hm : 250 ≤ m) (hb : m < 4500) :
    2000000*(m+1)*valeL m*27^m < 250^m := by
  let j := (m-250)/16
  have hj : j < 266 := by unfold j; omega
  have ha : 16*j+250 ≤ m := by unfold j; omega
  have ht : m ≤ 16*j+265 := by unfold j; omega
  have hl : valeL m ≤ lc (2*(16*j+265)+1) := by
    rw [←lc_spec]
    exact Nat.le_of_dvd (lcmUpto_pos _) (lcmUpto_dvd_lcmUpto (by omega : 2*m+1 ≤ _))
  have h1 := tight_table ⟨j,hj⟩
  have h2 : 2000000*(m+1)*valeL m*27^(16*j+250) < 1*250^(16*j+250) := by
    rw [one_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2000000 (by omega : m+1 ≤ 16*j+266)) hl)) h1
  simpa only [one_mul] using tight_raise h2 ha

end Coverage.CoprimeAttack.Fourth
