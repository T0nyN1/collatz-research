import Coverage.TrioPulseLength

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem pulse_height {x h r d D b : ℕ} (hh : 0<h) (hx : x+1=2^(h+r)*d)
    (hb : 3^(h+r+1)*d=2^D*b+1) (hl : 2^(r+D)<3^(r+2)) :
    3^(h-1)*(x+1)≤2^h*b := by
  have hd : 0<d := by
    by_contra! hi
    rw [show d=0 by omega,mul_zero] at hx
    omega
  have he : 2^D*(3^(h-1)*(2^r*d))<2^D*b+1 := by
    calc
      _ = 2^(r+D)*(3^(h-1)*d) := by rw [pow_add];ring
      _ < 3^(r+2)*(3^(h-1)*d) := Nat.mul_lt_mul_of_pos_right hl (by positivity)
      _ = _ := by rw [←mul_assoc,←pow_add,show r+2+(h-1)=h+r+1 by omega,hb]
  have hu := Nat.le_of_mul_le_mul_left (Nat.le_of_lt_succ he) (by positivity)
  rw [hx,pow_add,mul_assoc,mul_left_comm]
  exact Nat.mul_le_mul_left (2^h) hu

theorem pulse_peak {h : ℕ} (hh : 3≤h) : 2^h<3^(h-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [show 3+j-1=2+j by omega,pow_add,pow_add]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : (2:ℕ)^3<3^2)
    (by positivity : 0<2^j)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j))

theorem pulse_rise {x j d i : ℕ} (hx : x+1=2^j*d) (hi : 0 < i) (hl : i≤j) :
    x<F i x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [pow_add,mul_assoc] at hx
  have ht := (Guard.climb hx).1
  have hd : 0<2^k*d := by
    by_contra! hh
    rw [show 2^k*d=0 by omega,mul_zero] at hx
    omega
  have hm := Nat.mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ (by decide : (2:ℕ)<3) (by decide) hi.ne') hd
  omega

theorem pulse_plateau_of (Arg0 : type_of% @pulse_rise) {x j d D b : ℕ} (hx : x+1=2^j*d) (hD : 3≤D)
    (hb : 3^(j+1)*d=2^D*b+1) (hl : x<b) :
    ∀ i, 0 < i → i≤j+D → x<F i x := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (by omega : 2≤D)
  have ht := (Guard.climb hx).1
  rw [pow_succ',mul_assoc,hn,pow_add,show (2:ℕ)^2=4 by decide,mul_assoc 4] at hb
  have he : F (j+2) x=2^n*b := by
    rw [addF j 2]
    change T (T (F j x))=2^n*b
    unfold T
    split_ifs <;> omega
  intro i hi hu
  by_cases hj : i≤j
  · exact Arg0 hx hi hj
  by_cases hk : i=j+1
  · have hn' : 2≤2^n := by simpa using Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤n)
    have hh := Nat.mul_le_mul_right b hn'
    rw [hk,addF j 1]
    change x<T (F j x)
    unfold T
    split_ifs <;> omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : j+2 ≤ i)
  obtain ⟨l,hl'⟩ := Nat.exists_eq_add_of_le (by omega : k≤n)
  rw [hk,addF (j+2),he,hl',pow_add,mul_assoc,fan_halve]
  exact lt_of_lt_of_le hl (Nat.le_mul_of_pos_left _ (by positivity))

theorem pulse_plateau {x j d D b : ℕ} (hx : x+1=2^j*d) (hD : 3≤D)
    (hb : 3^(j+1)*d=2^D*b+1) (hl : x<b) :
    ∀ i, 0 < i → i≤j+D → x<F i x :=
  pulse_plateau_of pulse_rise hx hD hb hl

end
end Coverage.GcdAttack.Trio

