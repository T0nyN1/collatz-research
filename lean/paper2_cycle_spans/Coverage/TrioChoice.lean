import Coverage.TrioLCM
namespace Coverage.CoprimeAttack.Trio
open Coverage.Direct

theorem trio_round (n : ℕ) : (64*53^n/4^n+1)*4^n ≤ 65*53^n := by
  rw [add_mul,one_mul]
  exact (Nat.add_le_add (Nat.div_mul_le_self _ _)
    (Nat.pow_le_pow_left (by decide : 4 ≤ 53) n)).trans_eq (by ring)

theorem trio_spacing_of (L : type_of% @trio_lcm) {q m : ℕ} (hm : 250 ≤ m)
    (hq : 125^m ≤ 50*q*valeL m) : 20*(m+1)*(64*53^(m+1)/4^(m+1)+1) < q := by
  apply Nat.lt_of_mul_lt_mul_right (a:=4^(m+1)*(50*valeL m))
  calc
    _ = 20*(m+1)*((64*53^(m+1)/4^(m+1)+1)*4^(m+1))*(50*valeL m) := by ring
    _ ≤ 20*(m+1)*(65*53^(m+1))*(50*valeL m) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (trio_round _))
    _ = (20*65*53*50)*((m+1)*valeL m*53^m) := by rw [pow_succ]; ring
    _ ≤ (4*1300000)*((m+1)*valeL m*53^m) := Nat.mul_le_mul_right _ (by decide)
    _ = 4*(1300000*(m+1)*valeL m*53^m) := by ring
    _ < 4*500^m := Nat.mul_lt_mul_of_pos_left (L hm) (by decide)
    _ = 4*4^m*125^m := by rw [mul_assoc,←mul_pow,show (4:ℕ)*125=500 by decide]
    _ ≤ 4*4^m*(50*q*valeL m) := Nat.mul_le_mul_left _ hq
    _ = _ := by rw [pow_succ]; ring

theorem trio_start {q : ℕ} (hq : 10^540 < q) : 125^250 ≤ 50*q*valeL 250 := by
  have hl : 0 < valeL 250 := Nat.lcmUpto_pos _
  calc
    _ ≤ 10^540 := by decide +kernel
    _ ≤ q := hq.le
    _ ≤ 50*q := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ _ := Nat.le_mul_of_pos_right _ hl

theorem trio_choice_of (B : type_of% @vale_bound) (L : type_of% @trio_lcm)
    {q : ℕ} (hq : 10^540 < q) :
    ∃ n : ℕ, 251 ≤ n ∧ 50*q*valeL n < 125^n ∧ 20*n*(64*53^n/4^n+1) < q := by
  have hex : ∃ n : ℕ, 251 ≤ n ∧ 50*q*valeL n < 125^n := by
    let n := 50*q+251
    have he : 50*q < 2^n := lt_of_le_of_lt (by unfold n; omega) Nat.lt_two_pow_self
    refine ⟨n,by unfold n; omega,?_⟩
    calc
      _ ≤ 50*q*10^n := Nat.mul_le_mul_left _ (B n)
      _ < 2^n*10^n := Nat.mul_lt_mul_of_pos_right he (by positivity)
      _ ≤ 125^n := by rw [←mul_pow]; exact Nat.pow_le_pow_left (by decide) _
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find hex ≠ 0 by have := (Nat.find_spec hex).1; omega)
  have hh := Nat.find_spec hex
  rw [hk] at hh
  have hp : 125^k ≤ 50*q*valeL k := by
    by_cases he : k=250
    · subst k; exact trio_start hq
    have hm := Nat.find_min hex (show k < Nat.find _ by omega)
    exact le_of_not_gt (fun h => hm ⟨by omega,h⟩)
  exact ⟨k+1,hh.1,hh.2,trio_spacing_of L (by omega) hp⟩

theorem trio_choice {q : ℕ} (hq : 10^540 < q) :
    ∃ n : ℕ, 251 ≤ n ∧ 50*q*valeL n < 125^n ∧ 20*n*(64*53^n/4^n+1) < q :=
  trio_choice_of vale_bound trio_lcm hq

end Coverage.CoprimeAttack.Trio
