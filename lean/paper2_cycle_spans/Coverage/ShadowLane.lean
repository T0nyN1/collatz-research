import Coverage.ShadowPay
import Coverage.SevenDrop

namespace Coverage.RayAttack.Runaway
open Coverage.Direct Coverage.GcdAttack.Trio Collatz InverseBudget InverseOpt
  InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
set_option autoImplicit false
noncomputable section

/-- A 17-cycle phase, the initial odd part, and the gate suffix are independent. -/
structure ShadowLoop (g : ℕ) : Prop where
  pos : 0 < g
  small : g < 2048
  base : F 11 (2048-g)+g=2187
  count : odds 11 (2048-g)=7

structure ShadowLeg (d e b g c : ℕ) : Prop where
  pos : 1 ≤ b
  small : b < 2^e
  bound : c ≤ 14+2*d
  run : F e (2^e-b)+g=3^(14+2*d-c)
  count : odds e (2^e-b)=14+2*d-c

structure ShadowGate (L p v g c q w : ℕ) : Prop where
  small : w < 2^L
  base : g ≤ w
  align : 3^c*w=2^L*q+v
  run : F L (w-g)+1=3^p*q
  count : odds L (w-g)=p+c

theorem run_shadow_loop_of (B : type_of% @pay_lift) {g a u t : ℕ}
    (l : ShadowLoop g) (ha : a+g=2048^t*u) :
    F (11*t) a+g=2187^t*u ∧ odds (11*t) a=7*t := by
  induction t generalizing a u with
  | zero => simpa [F,odds] using ha
  | succ t ih =>
    let b := 2048^t*u
    rw [pow_succ',mul_assoc] at ha
    change a+g=2048*b at ha
    have he : a=2048-g+2^11*(b-1) := by
      have := l.pos
      have := l.small
      norm_num;omega
    obtain ⟨hf,ho⟩ := B (w:=b-1) (rfl : F 11 (2048-g)=F 11 (2048-g)) l.count
    rw [←he] at hf ho
    have hu : F 11 a+g=2048^t*(2187*u) := by
      rw [mul_left_comm (2048^t)]
      change _=2187*b
      have := l.base
      rw [hf];norm_num
      have := l.pos
      omega
    obtain ⟨h₁,h₂⟩ := ih hu
    rw [show 11*(t+1)=11+11*t by omega,addF,odds_join,ho]
    change _ ∧ 7+odds (11*t) (F 11 a)=_
    exact ⟨by rw [h₁,pow_succ];ring,by omega⟩

theorem run_shadow_loop {g a u t : ℕ} (l : ShadowLoop g) (ha : a+g=2048^t*u) :
    F (11*t) a+g=2187^t*u ∧ odds (11*t) a=7*t :=
  run_shadow_loop_of pay_lift l ha

theorem run_shadow_leg_of (B : type_of% @pay_lift)
    {d e b g c a u : ℕ} (p : ShadowLeg d e b g c) (ha : a+b=2^e*u) :
    F e a+g=3^(14+2*d-c)*u ∧ odds e a=14+2*d-c := by
  have hp : 0<u := by
    by_contra! hu
    rw [show u=0 by omega,mul_zero] at ha
    have := p.pos
    omega
  obtain ⟨w,rfl⟩ : ∃ w,u=w+1 := ⟨u-1,by omega⟩
  rw [mul_add,mul_one] at ha
  have he : a=2^e-b+2^e*w := by have := p.small;omega
  obtain ⟨hf,ho⟩ := B (w:=w) (rfl : F e (2^e-b)=F e (2^e-b)) p.count
  rw [he]
  have := p.run
  exact ⟨by rw [hf,mul_add (3^(14+2*d-c)) w,mul_one];omega,ho⟩

theorem run_shadow_leg {d e b g c a u : ℕ} (p : ShadowLeg d e b g c)
    (ha : a+b=2^e*u) :
    F e a+g=3^(14+2*d-c)*u ∧ odds e a=14+2*d-c :=
  run_shadow_leg_of pay_lift p ha

theorem shadow_split {d B k v q w y : ℕ} (hB : 0<B)
    (hd : Nat.Coprime B d) (hw : w<B)
    (hy : d*y=B*k+v) (hq : d*w=B*q+v) :
    ∃ j,y=w+B*j ∧ k=q+d*j := by
  have he : d*y ≡ d*w [MOD B] := by rw [hy,hq];simp [Nat.ModEq,Nat.add_mod]
  have hf : y ≡ w [MOD B] := Nat.ModEq.cancel_left_of_coprime hd he
  have hg : y=w+B*(y/B) := by
    unfold Nat.ModEq at hf
    rw [Nat.mod_eq_of_lt hw] at hf
    simpa only [hf] using (Nat.mod_add_div y B).symm
  refine ⟨_,hg,Nat.mul_left_cancel hB ?_⟩
  suffices h : B*k+v=B*(q+d*(y/B))+v by omega
  conv => lhs; rw [←hy,hg]
  calc
    d * (w+B*(y/B)) = d*w+B*(d*(y/B)) := by ring
    _ = B*(q+d*(y/B))+v := by rw [hq];ring

theorem run_shadow_gate_of (B : type_of% @pay_lift) (Q : type_of% @shadow_split)
    {L p v g c q w a y k : ℕ} (h : ShadowGate L p v g c q w)
    (ha : a+g=y) (hy : 3^c*y=2^L*k+v) :
    F L a+1=3^p*k ∧ odds L a=p+c := by
  have hc : Nat.Coprime (2^L) (3^c) :=
    Nat.Coprime.pow_right _ ((by decide : Nat.Coprime 2 3).pow_left _)
  obtain ⟨j,hj,hk⟩ := Q (by positivity) hc h.small hy h.align
  have he : a=w-g+2^L*j := by have := h.base;omega
  obtain ⟨hf,ho⟩ := B (w:=j) (rfl : F L (w-g)=F L (w-g)) h.count
  rw [he]
  have := h.run
  exact ⟨by rw [hf,hk,pow_add,mul_assoc,mul_add];omega,ho⟩

theorem run_shadow_gate {L p v g c q w a y k : ℕ} (h : ShadowGate L p v g c q w)
    (ha : a+g=y) (hy : 3^c*y=2^L*k+v) :
    F L a+1=3^p*k ∧ odds L a=p+c :=
  run_shadow_gate_of pay_lift shadow_split h ha hy

theorem run_shadow_lane_of (H : type_of% @run_shadow_leg) (C : type_of% @run_shadow_loop)
    {d e b g c a u n : ℕ} (l : ShadowLoop g) (p : ShadowLeg d e b g c)
    (ha : a+b=2^(22*n+e)*u) :
    F (22*n+e) a+g=3^(2*(7*(n+1)+d)-c)*u ∧
    odds (22*n+e) a=2*(7*(n+1)+d)-c := by
  have ht : 22*n+e=e+11*(2*n) := by omega
  have hc : a+b=2^e*(2048^(2*n)*u) := by
    rw [ha,ht,pow_add,pow_mul,mul_assoc]
    rfl
  obtain ⟨he,ho⟩ := H p hc
  have hq : F e a+g=2048^(2*n)*(3^(14+2*d-c)*u) := by rw [he,mul_left_comm]
  obtain ⟨h₁,h₂⟩ := C l hq
  rw [ht,addF,odds_join,ho]
  change _ ∧ 14+2*d-c+odds (11*(2*n)) (F e a)=_
  have := p.bound
  constructor
  · rw [h₁,show 2*(7*(n+1)+d)-c=7*(2*n)+(14+2*d-c) by omega,
      pow_add 3 (7*(2*n)),pow_mul 3 7,mul_assoc ((3^7)^(2*n))]
    rfl
  omega

theorem run_shadow_lane {d e b g c a u n : ℕ}
    (l : ShadowLoop g) (p : ShadowLeg d e b g c)
    (ha : a+b=2^(22*n+e)*u) :
    F (22*n+e) a+g=3^(2*(7*(n+1)+d)-c)*u ∧
    odds (22*n+e) a=2*(7*(n+1)+d)-c :=
  run_shadow_lane_of run_shadow_leg run_shadow_loop l p ha

end
end Coverage.RayAttack.Runaway

