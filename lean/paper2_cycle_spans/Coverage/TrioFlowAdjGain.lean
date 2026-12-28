import Coverage.FirstFork
import Coverage.Limit
import Coverage.Protect
import Coverage.StrictGain
import Coverage.TrioFlowSum
import InverseBudget
import InverseOpt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
-- T289 (audit copy): import block pruned; removed: Coverage.TrioFlowBound

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem flow_adj_main_gain {s v u h b : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (ha : 3^(s-1)*u=4^h*b+1) :
    3*4^(s+h)*(3^h*b)<3^(s+h)*v := by
  have ht : 3^s*u=3*(3^(s-1)*u) := by
    rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤s)]
  have he : 3*4^(s+h)*(3^h*b)+4^s*3^(h+1)+3^(s+h)=3^(s+h)*v := by
    calc
      _ = 4^s*3^h*(3^s*u)+3^(s+h) := by rw [ht,ha,pow_add 4,pow_succ'];ring
      _ = _ := by rw [hv,pow_add];ring
  have hp : 0<3^(s+h) := by positivity
  omega

theorem flow_adj_forward_gain {s v u h b : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (hh : 2≤h) (ha : 3^(s-1)*u=4^h*b+1) :
    9*4^(s+h)*(3^(h-1)*b)<3^(s+h)*v := by
  have hg := flow_adj_main_gain hs hv ha
  have ht : 3^h=3*3^(h-1) := by rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤h)]
  calc
    _ = 3*4^(s+h)*(3^h*b) := by rw [ht];ring
    _ < _ := hg

theorem flow_adj_forward_charge {s v u h b : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (hh : 2≤h) (ha : 3^(s-1)*u=4^h*b+1) (hb : b%2=1) :
    FlowCharge v (3^(h-1)*b) 1 (s+h) 0 := by
  have hp : 0<b := by omega
  refine ⟨by positivity,?_⟩
  have hg := flow_adj_forward_gain hs hv hh ha
  simp only [pow_one,pow_zero,mul_one,add_zero]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4≤9))) hg.le

theorem flow_adj_reverse_gain {s v u h b r w : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (ha : 3^(s-1)*u=4^h*(2*b)+1) (hb : b%2=1)
    (hr : FirstEven (3^h*b) r) (hw : F r (3^h*b)=4*w) :
    12*2^r*4^(s+h)*w<3^(s+h+r)*v := by
  obtain ⟨e,he⟩ := odd_power _ _ hr.2
  have hf := (Guard.climb he).1
  rw [hw] at hf
  have hp : 0<b := by omega
  have hg : 0<3^h*b := by positivity
  have hl : 3^h*b+1≤3^h*(2*b) := by rw [mul_left_comm (3^h) 2];omega
  have hm : 2^r*(4*w)<3^r*(3^h*(2*b)) := by
    calc
      _ < 2^r*(4*w+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = 3^r*(3^h*b+1) := by rw [hf,he,mul_left_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hl
  calc
    _ = 3*4^(s+h)*(2^r*(4*w)) := by ring
    _ < 3*4^(s+h)*(3^r*(3^h*(2*b))) := Nat.mul_lt_mul_of_pos_left hm (by positivity)
    _ = 3^r*(3*4^(s+h)*(3^h*(2*b))) := by ring
    _ < 3^r*(3^(s+h)*v) := Nat.mul_lt_mul_of_pos_left (flow_adj_main_gain hs hv ha) (by positivity)
    _ = _ := by rw [pow_add 3 (s+h) r];ring

theorem flow_adj_reverse_charge {s v u h b r w : ℕ} (hs : 5≤s) (hv : v=4^s*u+1)
    (ha : 3^(s-1)*u=4^h*(2*b)+1) (hb : b%2=1)
    (hr : FirstEven (3^h*b) r) (hw : F r (3^h*b)=4*w) :
    FlowCharge v w 1 (s+h) r := by
  have hp : 0<b := by omega
  have hg : 0<3^h*b := by positivity
  have hu : 0<F r (3^h*b) := positive_orbit hg r
  have hf := flow_adj_reverse_gain hs hv ha hb hr hw
  refine ⟨by omega,?_⟩
  rw [pow_one]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by decide : 4≤12)))) hf.le

end
end Coverage.GcdAttack.Trio

