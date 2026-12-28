import Coverage.TrioRollTower
import Coverage.FanAt

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- The modulus is the true number of halving clocks; the final integer need not be odd. -/
theorem pulse_high {x j d D b : ℕ} (hx : x+1=2^j*d) (hD : 2≤D)
    (hb : 3^(j+1)*d=2^D*b+1) :
    F (j+D) x=b ∧ F (j+D) (3*x+2)=b := by
  have hz := (Guard.climb hx).1
  have ht : 3*x+2+1=2^j*(3*d) := by rw [mul_left_comm,←hx];omega
  have hh := (Guard.climb ht).1
  rw [pow_succ',mul_assoc] at hb
  rw [mul_left_comm (3^j) 3] at hh
  have hg : F j (3*x+2)=2^D*b := by omega
  rw [addF j D,addF j D,hg,fan_halve]
  refine ⟨?_,rfl⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hD
  rw [pow_add,mul_assoc,show (2:ℕ)^2=4 by decide] at hb
  have he : F 2 (F j x)=2^k*b := by
    change T (T (F j x))=2^k*b
    unfold T
    split_ifs <;> omega
  rw [addF 2 k,he,fan_halve]

/-- Removing h powers of three gives an exact price, before any comparison with x. -/
theorem pulse_low {h l d D b c : ℕ} (hh : 0<h) (hc : 2^D=3^h*c+1)
    (hb : 3^(h+l)*d=2^D*b+1) :
    ∃ u a, b+1=3^h*u ∧ 2^D*u=3^l*d+c ∧ 0<a ∧ a+1=2^h*u ∧ F h a=b := by
  have he : 2^D*(b+1)=3^h*(3^l*d+c) := by
    rw [pow_add,mul_assoc] at hb
    rw [mul_add (3^h),show 2^D*(b+1)=2^D*b+2^D by ring]
    omega
  have hg : 3^h ∣ b+1 := by
    apply ((by decide : Nat.Coprime 3 2).pow h D).dvd_of_dvd_mul_left
    exact ⟨_,he⟩
  obtain ⟨u,hu⟩ := hg
  have hs : 2^D*u=3^l*d+c := by
    rw [hu,mul_left_comm] at he
    exact Nat.eq_of_mul_eq_mul_left (by positivity) he
  have hp : 0<u := by
    by_contra! hy
    rw [show u=0 by omega,mul_zero] at hu
    omega
  have hm := Nat.one_lt_pow hh.ne' (by decide : 1<2)
  have hq : 1<2^h*u := lt_of_lt_of_le hm (Nat.le_mul_of_pos_right _ hp)
  let a := 2^h*u-1
  have ha : a+1=2^h*u := by unfold a;omega
  have ht := (Guard.climb ha).1
  exact ⟨u,a,hu,hs,by omega,ha,by omega⟩

end
end Coverage.GcdAttack.Trio

