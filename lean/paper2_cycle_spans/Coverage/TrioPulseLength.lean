import Coverage.TrioPulseGate

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem pulse_period (h : ℕ) : ∃ c, 2^(2*3^h)=3^(h+1)*c+1 ∧ c%3=1 := by
  induction h with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ h ih =>
    obtain ⟨c,hc,hr⟩ := ih
    let a := 3^h*c
    have he : 2^(2*3^h)=3*a+1 := by rw [hc,pow_succ' 3,mul_assoc]
    refine ⟨c*(3*a^2+3*a+1),?_,?_⟩
    · rw [pow_succ 3 h,←mul_assoc,pow_mul,he,pow_succ' 3 (h+1),pow_succ' 3 h]
      unfold a
      ring
    · have hf : (3*a^2+3*a+1)%3=1 := by omega
      rw [Nat.mul_mod,hr,hf]

theorem pulse_multiple_of (Arg0 : type_of% @pulse_period) {h D : ℕ} (hd : 2*3^h ∣ D) :
    ∃ c, 2^D=3^(h+1)*c+1 := by
  obtain ⟨a,ha,_⟩ := Arg0 h
  obtain ⟨q,rfl⟩ := hd
  rw [pow_mul,ha]
  induction q with
  | zero => exact ⟨0,by simp⟩
  | succ q ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨3^(h+1)*a*c+c+a,?_⟩
    rw [pow_succ,hc]
    ring

theorem pulse_multiple {h D : ℕ} (hd : 2*3^h ∣ D) :
    ∃ c, 2^D=3^(h+1)*c+1 :=
  pulse_multiple_of pulse_period hd

/-- A crossing for each prescribed number of halvings, computed using integers only. -/
theorem pulse_cross {D : ℕ} (hD : 4≤D) :
    ∃ r, D≤r+3 ∧ 3^(r+1)+2^D≤2^(D+r) ∧ 2^(r+D)<3^(r+2) := by
  have hex : ∃ n : ℕ, 2^(n+D)<3^(n+2) := by
    refine ⟨2*D,?_⟩
    have hh := Nat.pow_le_pow_left (by decide : 8≤9) D
    have hp : 0<9^D := by positivity
    rw [show 2*D+D=3*D by omega,pow_mul,pow_add,pow_mul,
      show (2:ℕ)^3=8 by decide,show (3:ℕ)^2=9 by decide]
    omega
  let r := Nat.find hex
  have hr : 2^(r+D)<3^(r+2) := Nat.find_spec hex
  have hp : 0<r := by
    by_contra! h
    rw [show r=0 by omega,zero_add,zero_add] at hr
    have hh := Nat.pow_le_pow_right (by decide : 0<2) hD
    norm_num at hh hr
    omega
  have ht := Nat.find_min hex (show r-1<r by omega)
  have hi : 3^(r+1)+2^D≤2^(D+r) := by
    rw [show r-1+2=r+1 by omega] at ht
    rw [show D+r=r-1+D+1 by omega,pow_succ' 2]
    have hh := Nat.pow_le_pow_right (by decide : 0<2) (by omega : D≤r-1+D)
    omega
  refine ⟨r,?_,hi,hr⟩
  by_contra! hl
  have hh := Nat.pow_le_pow_left (by decide : 3≤4) r
  have hm := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2*r+4≤r+D)
  rw [pow_add 2 (2*r) 4,pow_mul,show (2:ℕ)^2=4 by decide,show (2:ℕ)^4=16 by decide] at hm
  rw [pow_add 3 r] at hr
  norm_num at hr
  omega

end
end Coverage.GcdAttack.Trio

