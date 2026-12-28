import Coverage.CrossFlip
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

structure CrossTail (x L A i h c : ℕ) : Prop where
  tick : arcTick x (i+L)+h=arcTick x i+A
  step : arcOdd x (i+L)=2^h*arcOdd x i+c
  pos : 0<c
  odd : c%2=1
  small : 3*c+1 < 2^h
  big : 3 ≤ h

theorem cross_shape_of (D : type_of% @cross_scale) {x p q L A i : ℕ}
    (l : ArcLoop x p q) (hs : CrossSwap x L A i) :
    ∃ h c, CrossTail x L A i h c := by
  have d := D l
  obtain ⟨h₁,h₂⟩ := hs
  unfold CrossFall at h₂
  unfold CrossUp at h₁
  rw [show i+1+L=i+L+1 by omega,d.step,d.step,mul_add,
    mul_left_comm (2^A) 3,←pow_add] at h₂
  have ht : arcTick x (i+L) < A+arcTick x i := by
    by_contra! hn
    have hm : (2:ℕ)^(A+arcTick x i) ≤ 2^arcTick x (i+L) := Nat.pow_le_pow_right (by decide) hn
    omega
  obtain ⟨h,he⟩ := Nat.exists_eq_add_of_le ht.le
  have hp : 0<h := by omega
  unfold crossZ at h₁ h₂
  rw [←mul_assoc,←pow_add,he,pow_add,mul_assoc] at h₁
  have hu := (Nat.mul_lt_mul_left (by positivity)).mp h₁
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hu.le
  have hk : 0<c := by omega
  have hv : 3*c+1 < 2^h := by
    rw [←mul_assoc (2^A),←pow_add,he,pow_add,hc] at h₂
    apply (Nat.mul_lt_mul_left (show 0 < 2^arcTick x (i+L) by positivity)).mp
    nlinarith only [h₂]
  have hh : 3 ≤ h := by
    by_contra! hn
    have : 2^h ≤ (2:ℕ)^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [add_comm] at he
  refine ⟨h,c,he.symm,hc,hk,?_,hv,hh⟩
  have ho := d.clocks.odd (i+L)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [hc,pow_succ',mul_assoc] at ho
  omega

theorem cross_shape {x p q L A i : ℕ} (l : ArcLoop x p q)
    (hs : CrossSwap x L A i) : ∃ h c, CrossTail x L A i h c :=
  cross_shape_of cross_scale l hs
end
end Coverage.Direct
