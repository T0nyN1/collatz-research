import Coverage.ValeBound
namespace Coverage.CoprimeAttack.Trio
open Coverage.Direct Coverage.Sep Nat

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 24000 in
set_option exponentiation.threshold 7000 in
theorem trio_table :
    ∀ j : Fin 93, 1300000*(20*j.val+270)*lc (2*(20*j.val+269)+1)*53^(20*j.val+250) <
      500^(20*j.val+250) := by
  decide +kernel

theorem trio_raise {a b s t : ℕ} (h : a*53^s < b*500^s) (ht : s ≤ t) :
    a*53^t < b*500^t := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [pow_add,pow_add,←mul_assoc,←mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < 53^r)).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 53 ≤ 500) r))

theorem trio_first {m : ℕ} (hm : 250 ≤ m) (hb : m < 2100) :
    1300000*(m+1)*valeL m*53^m < 500^m := by
  let j := (m-250)/20
  have hj : j < 93 := by unfold j; omega
  have ha : 20*j+250 ≤ m := by unfold j; omega
  have ht : m ≤ 20*j+269 := by unfold j; omega
  have hl : valeL m ≤ lc (2*(20*j+269)+1) := by
    rw [←lc_spec]
    exact Nat.le_of_dvd (lcmUpto_pos _) (lcmUpto_dvd_lcmUpto (by omega : 2*m+1 ≤ _))
  have h1 := trio_table ⟨j,hj⟩
  have h2 : 1300000*(m+1)*valeL m*53^(20*j+250) < 1*500^(20*j+250) := by
    rw [one_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left 1300000 (by omega : m+1 ≤ 20*j+270)) hl)) h1
  simpa only [one_mul] using trio_raise h2 ha

end Coverage.CoprimeAttack.Trio
