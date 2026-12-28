import Coverage.TrioTable
import Coverage.TrioCost
namespace Coverage.CoprimeAttack.Trio
open Coverage.Direct Coverage.Sep Nat

set_option exponentiation.threshold 5000 in
theorem trio_exp (j : ℕ) (hj : 141 ≤ j) :
    36*432^(10*j)*53^(25*j-30) < 13^(2*j)*500^(25*j-30) := by
  induction j, hj using Nat.le_induction with
  | base => decide +kernel
  | succ j hj ih =>
    have h : 432^10*53^25 < 13^2*500^25 := by decide
    calc
      _ = (36*432^(10*j)*53^(25*j-30))*(432^10*53^25) := by
        rw [show 10*(j+1)=10*j+10 by omega,show 25*(j+1)-30=25*j-30+25 by omega,
          pow_add,pow_add]
        ring
      _ < (13^(2*j)*500^(25*j-30))*(13^2*500^25) :=
        (Nat.mul_lt_mul_of_pos_right ih (by positivity)).trans_le (Nat.mul_le_mul_left _ h.le)
      _ = _ := by
        rw [show 2*(j+1)=2*j+2 by omega,show 25*(j+1)-30=25*j-30+25 by omega,
          pow_add,pow_add]
        ring

theorem trio_step {j d : ℕ} (hj : 141 ≤ j) (hd : 25*j-30 ≤ 2*d) :
    6*432^(5*j)*53^d < 13^j*500^d := by
  have he := trio_raise (trio_exp j hj) hd
  by_contra! h
  have hp := Nat.pow_le_pow_left h 2
  rw [mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,
    show 5*j*2=10*j by omega,show j*2=2*j by omega,show d*2=2*d by omega] at hp
  exact (Nat.not_le_of_gt he) hp

theorem trio_bound_of (C : type_of% @trio_cost) {j m k : ℕ}
    (hj : 141 ≤ j) (hm : 2*m+1 ≤ 30*j) (hk : 5*j ≤ 2*k+1) :
    13^j*valeL m ≤ 432^(5*j)*valeL k := by
  calc
    _ ≤ 13^j*lcmUpto (30*j) :=
      Nat.mul_le_mul_left _ (Nat.le_of_dvd (lcmUpto_pos _) (lcmUpto_dvd_lcmUpto hm))
    _ ≤ 432^(5*j)*lcmUpto (5*j) := C (by omega)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd (lcmUpto_pos _) (lcmUpto_dvd_lcmUpto hk))

theorem trio_lcm_of (C : type_of% @trio_cost) (F : type_of% @trio_first)
    {m : ℕ} (hm : 250 ≤ m) : 1300000*(m+1)*valeL m*53^m < 500^m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m < 2100
    · exact F hm h
    let j := m/15+1
    let k := 5*j/2
    have hj : 141 ≤ j := by unfold j; omega
    have h1 : 2*m+1 ≤ 30*j := by unfold j; omega
    have h2 : 5*j ≤ 2*k+1 := by unfold k; omega
    have h3 : k < m := by unfold k j; omega
    have h4 : m+1 ≤ 6*(k+1) := by omega
    have h5 : 25*j-30 ≤ 2*(m-k) := by unfold k j; omega
    have h6 := trio_bound_of C hj h1 h2
    have h7 := ih k h3 (by omega)
    have h8 := trio_step hj h5
    have e : k+(m-k) = m := by omega
    apply Nat.lt_of_mul_lt_mul_left (a:=13^j)
    calc
      _ = 1300000*((m+1)*(13^j*valeL m))*53^m := by ring
      _ ≤ 1300000*((6*(k+1))*(432^(5*j)*valeL k))*53^m :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul h4 h6))
      _ = (1300000*(k+1)*valeL k*53^k)*(6*432^(5*j)*53^(m-k)) := by
        rw [show (53:ℕ)^m=53^k*53^(m-k) by rw [←pow_add,e]]
        ring
      _ < 500^k*(13^j*500^(m-k)) :=
        (Nat.mul_lt_mul_of_pos_right h7 (by positivity)).trans_le
          (Nat.mul_le_mul_left _ h8.le)
      _ = _ := by
        rw [show (500:ℕ)^m=500^k*500^(m-k) by rw [←pow_add,e]]
        ring

theorem trio_lcm {m : ℕ} (hm : 250 ≤ m) :
    1300000*(m+1)*valeL m*53^m < 500^m :=
  trio_lcm_of trio_cost trio_first hm

end Coverage.CoprimeAttack.Trio
