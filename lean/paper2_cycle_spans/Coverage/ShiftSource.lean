import Coverage.FanAt
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem shift_source_of (B : type_of% @odd_fan_run) (H : type_of% @fan_halve)
    {s x k j l : ℕ} (ho : s%2=1)
    (hd : 3^k ∣ 2^l*oddFan j s+1)
    (hc : 2^k*(2^l*oddFan j s+1)<3^k*(x+1)) :
    ∃ a, 0<a ∧ a<x ∧ 3^k*(a+1)=2^k*(2^l*oddFan j s+1) ∧
      F (k+l+(2*j+1)) a=T s := by
  obtain ⟨hu,he⟩ := B ho j
  obtain ⟨u,h⟩ := hd
  have hp : 0<2^l*oddFan j s :=
    Nat.mul_pos (by positivity) (by omega)
  have hz : 0<u := by by_contra! hn;rw [show u=0 by omega,mul_zero] at h;omega
  have hg : 1<2^k*u := by
    cases k with
    | zero => simp only [pow_zero,one_mul] at h ⊢;omega
    | succ k =>
      have : 0<2^k*u := by positivity
      rw [pow_succ',mul_assoc]
      omega
  let a := 2^k*u-1
  have ha : a+1=2^k*u := by unfold a;omega
  have hf : 3^k*(a+1)=2^k*(2^l*oddFan j s+1) := by rw [ha,h,mul_left_comm]
  rw [←hf] at hc
  have hl := Nat.lt_of_mul_lt_mul_left hc
  have hh := (Guard.climb ha).1
  refine ⟨a,by omega,by omega,hf,?_⟩
  rw [addF (k+l),addF k,show F k a=2^l*oddFan j s by omega,H,he]

theorem shift_source {s x k j l : ℕ} (ho : s%2=1)
    (hd : 3^k ∣ 2^l*oddFan j s+1)
    (hc : 2^k*(2^l*oddFan j s+1)<3^k*(x+1)) :
    ∃ a, 0<a ∧ a<x ∧ 3^k*(a+1)=2^k*(2^l*oddFan j s+1) ∧
      F (k+l+(2*j+1)) a=T s :=
  shift_source_of odd_fan_run fan_halve ho hd hc
end
end Coverage.Direct
