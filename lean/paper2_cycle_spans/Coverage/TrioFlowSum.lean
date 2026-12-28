import Coverage.TrioFlowGain

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- A multiplicative bound that can be tracked separately from the arm orientation. -/
def FlowCharge (v w j c r : ℕ) : Prop :=
  0<w ∧ 4^j*2^r*4^c*w≤3^(c+r)*v

theorem flow_forward_charge {s v u h b : ℕ} (hv : v=4^s*u+1)
    (hh : 0<h) (ha : 3^s*u=4^h*(2*b)+1) (hb : b%2=1) :
    FlowCharge v (3^(h-1)*b) 1 (s+h) 0 := by
  have hp : 0<b := by omega
  refine ⟨by positivity,?_⟩
  have hg := flow_forward_gain hv hh ha
  simp only [pow_one,pow_zero,mul_one,add_zero]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4≤6))) hg.le

theorem flow_reverse_charge {s v u h b d r w : ℕ} (hv : v=4^s*u+1)
    (hh : 0<h) (ha : 3^s*u=4^h*b+1) (hb : b%2=1)
    (hd : d=(3^h*b+1)/2) (hr : FirstEven d r) (hw : F r d=4*w) :
    FlowCharge v w 1 (s+h) r := by
  have hp : 0<b := by omega
  have hg : 0<3^h*b := by positivity
  have hu : 0<F r d := positive_orbit (by omega : 0<d) r
  exact ⟨by omega,(flow_reverse_gain hv hh ha hb hd hr hw).le⟩

theorem FlowCharge.empty {v : ℕ} (hv : 0<v) : FlowCharge v v 0 0 0 :=
  ⟨hv,by simp⟩

theorem FlowCharge.join {v w z j c r l a b : ℕ}
    (hh : FlowCharge v w j c r) (ht : FlowCharge w z l a b) :
    FlowCharge v z (j+l) (c+a) (r+b) := by
  refine ⟨ht.1,?_⟩
  calc
    _ = 4^j*2^r*4^c*(4^l*2^b*4^a*z) := by rw [pow_add,pow_add,pow_add];ring
    _ ≤ 4^j*2^r*4^c*(3^(a+b)*w) := Nat.mul_le_mul_left _ ht.2
    _ = 3^(a+b)*(4^j*2^r*4^c*w) := by ring
    _ ≤ 3^(a+b)*(3^(c+r)*v) := Nat.mul_le_mul_left _ hh.2
    _ = _ := by rw [←mul_assoc,←pow_add,show a+b+(c+r)=c+a+(r+b) by omega]

theorem flow_group {c r : ℕ} (h : 3*r≤2*c) : 3^(c+r)≤2^r*4^c := by
  let i := r/2
  have hi : r=2*i ∨ r=2*i+1 := by unfold i;omega
  have hm := Nat.pow_le_pow_left (by decide : 243≤256) i
  rcases hi with hr|hr
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 3*i≤c)
    have hl := Nat.pow_le_pow_left (by decide : 3≤4) k
    calc
      _ = 243^i*3^k := by
        rw [show c+r=5*i+k by omega,pow_add,pow_mul]
        rfl
      _ ≤ 256^i*4^k := Nat.mul_le_mul hm hl
      _ = _ := by rw [hr,hk,pow_add,pow_mul,pow_mul,←mul_assoc,←mul_pow];rfl
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 3*i+2≤c)
  have hl := Nat.pow_le_pow_left (by decide : 3≤4) k
  calc
    _ = 27*(243^i*3^k) := by
      rw [show c+r=3+(5*i+k) by omega,pow_add,pow_add 3 (5*i),pow_mul]
      rfl
    _ ≤ 32*(256^i*4^k) := Nat.mul_le_mul (by decide) (Nat.mul_le_mul hm hl)
    _ = _ := by
      rw [hr,hk,pow_succ',pow_add 4,pow_add 4 (3*i),pow_mul,pow_mul,
        show (256:ℕ)=2^2*4^3 by decide,mul_pow]
      ring

end
end Coverage.GcdAttack.Trio

