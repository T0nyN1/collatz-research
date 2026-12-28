import Coverage.TrioFlowCut

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem flow_main_gain {s v u h b : ℕ} (hv : v=4^s*u+1) (ha : 3^s*u=4^h*b+1) :
    4^(s+h)*(3^h*b)<3^(s+h)*v := by
  have he : 4^(s+h)*(3^h*b)+4^s*3^h+3^(s+h)=3^(s+h)*v := by
    calc
      _ = 4^s*3^h*(3^s*u)+3^(s+h) := by rw [ha,pow_add 4];ring
      _ = _ := by rw [hv,pow_add];ring
  have hp : 0<3^(s+h) := by positivity
  omega

theorem flow_forward_gain {s v u h b : ℕ} (hv : v=4^s*u+1)
    (hh : 0<h) (ha : 3^s*u=4^h*(2*b)+1) :
    6*4^(s+h)*(3^(h-1)*b)<3^(s+h)*v := by
  have hg := flow_main_gain hv ha
  have ht : 3^h=3*3^(h-1) := by rw [←pow_succ',Nat.sub_add_cancel hh]
  calc
    _ = 4^(s+h)*(3^h*(2*b)) := by rw [ht];ring
    _ < _ := hg

theorem flow_forward_drop {s v u h b : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (hh : 0<h) (ha : 3^s*u=4^h*(2*b)+1) :
    33*(3^(h-1)*b)<v := by
  have hg := flow_forward_gain hv hh ha
  have hl : 33*3^(s+h)≤6*4^(s+h) := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (by omega : 6≤s+h)
    rw [hm,pow_add,pow_add,←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) m)
  apply Nat.lt_of_mul_lt_mul_left (a:=3^(s+h))
  rw [←mul_assoc,mul_comm (3^(s+h)) 33]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hl) hg

theorem flow_reverse_gain {s v u h b d r w : ℕ} (hv : v=4^s*u+1)
    (hh : 0<h) (ha : 3^s*u=4^h*b+1) (hb : b%2=1)
    (hd : d=(3^h*b+1)/2) (hr : FirstEven d r) (hw : F r d=4*w) :
    4*2^r*4^(s+h)*w<3^(s+h+r)*v := by
  obtain ⟨e,he⟩ := odd_power _ _ hr.2
  have hf := (Guard.climb he).1
  rw [hw] at hf
  have hl : d+1≤3^h*b := by
    have hg : 3≤3^h*b := by
      obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hh
      rw [hi,pow_add,pow_one,mul_assoc]
      have hp : 0<b := by omega
      have := show 0<3^i*b from by positivity
      omega
    omega
  have hm : 2^r*(4*w)<3^r*(3^h*b) := by
    calc
      _ < 2^r*(4*w+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = 3^r*(d+1) := by rw [hf,he,mul_left_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hl
  calc
    _ = 4^(s+h)*(2^r*(4*w)) := by ring
    _ < 4^(s+h)*(3^r*(3^h*b)) := Nat.mul_lt_mul_of_pos_left hm (by positivity)
    _ = 3^r*(4^(s+h)*(3^h*b)) := by ring
    _ < 3^r*(3^(s+h)*v) := Nat.mul_lt_mul_of_pos_left (flow_main_gain hv ha) (by positivity)
    _ = _ := by rw [pow_add 3 (s+h) r];ring

end
end Coverage.GcdAttack.Trio

