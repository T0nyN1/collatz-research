import Coverage.ShadowLane

namespace Coverage.RayAttack.Runaway
open Coverage.Direct Coverage.GcdAttack.Trio Collatz InverseBudget InverseOpt
  InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
set_option autoImplicit false
noncomputable section

theorem shadow_visit_of (G : type_of% @Guard.climb) (C : type_of% @run_shadow_lane)
    (P : type_of% @run_shadow_gate) {d e b g c L p v q w a n r u z k : ℕ}
    (l : ShadowLoop g) (b₀ : ShadowLeg d e b g c) (s : ShadowGate L p v g c q w)
    (ha : a+1=2^r*z) (hz : 2^(22*n+e)*u=3^r*z+(b-1))
    (hk : 9^(7*(n+1)+d)*u=2^L*k+v) :
    F (r+(22*n+e)+L) a+1=3^p*k ∧
    odds (r+(22*n+e)+L) a=r+2*(7*(n+1)+d)+p := by
  obtain ⟨hg,ho⟩ := G ha
  obtain ⟨hc,hr⟩ := C (a:=F r a) (u:=u) (n:=n) l b₀ (by have := b₀.pos;omega)
  have ht := b₀.bound
  have hw : 3^c*(3^(2*(7*(n+1)+d)-c)*u)=2^L*k+v := by
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le (by omega : c≤2*(7*(n+1)+d)),pow_mul]
    exact hk
  obtain ⟨he,hy⟩ := P s hc hw
  rw [addF (r+(22*n+e)),addF r,odds_join (r+(22*n+e)),odds_join r,orbit_join,ho]
  change _ ∧ r+odds (22*n+e) (F r a)+odds L (F (22*n+e) (F r a))=_
  exact ⟨he,by omega⟩

theorem shadow_visit {d e b g c L p v q w a n r u z k : ℕ}
    (l : ShadowLoop g) (b₀ : ShadowLeg d e b g c) (s : ShadowGate L p v g c q w)
    (ha : a+1=2^r*z) (hz : 2^(22*n+e)*u=3^r*z+(b-1))
    (hk : 9^(7*(n+1)+d)*u=2^L*k+v) :
    F (r+(22*n+e)+L) a+1=3^p*k ∧
    odds (r+(22*n+e)+L) a=r+2*(7*(n+1)+d)+p :=
  shadow_visit_of Guard.climb run_shadow_lane run_shadow_gate l b₀ s ha hz hk

theorem shadow_source {d e b g c x n r u : ℕ}
    (p : ShadowLeg d e b g c) (hu : 0<u) (hr : 0<r)
    (hv : 3^r ∣ 2^(22*n+e)*u-(b-1))
    (hf : 2^r*(2^(22*n+e)*u-(b-1)) ≤ 3^r*x) :
    ∃ a z, 0<a ∧ a<x ∧ a+1=2^r*z ∧ 2^(22*n+e)*u=3^r*z+(b-1) := by
  have hb : b<2^(22*n+e)*u :=
    p.small.trans_le ((Nat.pow_le_pow_right (by decide : 0<2) (show e≤22*n+e by omega)).trans
      (Nat.le_mul_of_pos_right _ hu))
  obtain ⟨z,hv⟩ := hv
  have he : 2^(22*n+e)*u=3^r*z+(b-1) := by omega
  have hs : 0<z := by
    by_contra! hd
    rw [show z=0 by omega,mul_zero] at he
    omega
  have hh : 2≤2^r := Nat.pow_le_pow_right (by decide : 0<2) hr
  have hp := Nat.mul_le_mul hh hs
  have hl : 2^r*z≤x := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<3^r by positivity)
    rw [mul_left_comm,←hv]
    exact hf
  exact ⟨2^r*z-1,z,by omega,by omega,by omega,he⟩

theorem shadow_pay_of (S : type_of% @shadow_source) (V : type_of% @shadow_visit)
    {d e b g c L p v q w x n r u k : ℕ}
    (l : ShadowLoop g) (b₀ : ShadowLeg d e b g c) (s : ShadowGate L p v g c q w)
    (hu : 0<u) (hk : 9^(7*(n+1)+d)*u=2^L*k+v)
    (hr : 0<r) (hv : 3^r ∣ 2^(22*n+e)*u-(b-1))
    (hf : 2^r*(2^(22*n+e)*u-(b-1)) ≤ 3^r*x) :
    ∃ a, 0<a ∧ a<x ∧ F (r+(22*n+e)+L) a=3^p*k-1 ∧
      odds (r+(22*n+e)+L) a=r+2*(7*(n+1)+d)+p := by
  obtain ⟨a,z,ha,hx,he,hb⟩ := S b₀ hu hr hv hf
  obtain ⟨hc,ho⟩ := V l b₀ s he hb hk
  exact ⟨a,ha,hx,by omega,ho⟩

theorem shadow_pay {d e b g c L p v q w x n r u k : ℕ}
    (l : ShadowLoop g) (b₀ : ShadowLeg d e b g c) (s : ShadowGate L p v g c q w)
    (hu : 0<u) (hk : 9^(7*(n+1)+d)*u=2^L*k+v)
    (hr : 0<r) (hv : 3^r ∣ 2^(22*n+e)*u-(b-1))
    (hf : 2^r*(2^(22*n+e)*u-(b-1)) ≤ 3^r*x) :
    ∃ a, 0<a ∧ a<x ∧ F (r+(22*n+e)+L) a=3^p*k-1 ∧
      odds (r+(22*n+e)+L) a=r+2*(7*(n+1)+d)+p :=
  shadow_pay_of shadow_source shadow_visit l b₀ s hu hk hr hv hf

theorem shadow_roll_of (N : type_of% @shadow_pay) (F₀ : type_of% @seven_fork)
    (B : type_of% @seven_block)
    {d e b g c m h q w x n r u k : ℕ}
    (l : ShadowLoop g) (b₀ : ShadowLeg d e b g c)
    (s : ShadowGate (2*h+1) (h+1) 1 g c q w)
    (H : SevenData m (7*(n+1)+d) u h k) (R : RollBase x m)
    (hr : 0<r) (hf : 2^r*(2^(22*n+e)*u-(b-1)) ≤ 3^r*(3*m)) :
    ¬ 3^r ∣ 2^(22*n+e)*u-(b-1) := by
  intro hv
  have hk : 9^(7*(n+1)+d)*u=2^(2*h+1)*k+1 := by
    rw [pow_succ',pow_mul 2 2]
    exact H.land
  obtain ⟨a,ha,hx,he,_⟩ := N l b₀ s H.pos hk hr hv hf
  exact B R (F₀ R H).2 ⟨a,ha,hx,_,he⟩

theorem shadow_roll {d e b g c m h q w x n r u k : ℕ}
    (l : ShadowLoop g) (b₀ : ShadowLeg d e b g c)
    (s : ShadowGate (2*h+1) (h+1) 1 g c q w)
    (H : SevenData m (7*(n+1)+d) u h k) (R : RollBase x m)
    (hr : 0<r) (hf : 2^r*(2^(22*n+e)*u-(b-1)) ≤ 3^r*(3*m)) :
    ¬ 3^r ∣ 2^(22*n+e)*u-(b-1) :=
  shadow_roll_of shadow_pay seven_fork seven_block l b₀ s H R hr hf

theorem shadow_drop_of (K : type_of% @shadow_roll)
    {d e b g c m h q w n r u k : ℕ}
    (l : ShadowLoop g) (b₀ : ShadowLeg d e b g c)
    (s : ShadowGate (2*h+1) (h+1) 1 g c q w)
    (H : SevenData m (7*(n+1)+d) u h k)
    (hr : 0<r) (hv : 3^r ∣ 2^(22*n+e)*u-(b-1))
    (hf : 2^r*(2^(22*n+e)*u-(b-1)) ≤ 3^r*(3*m)) :
    ∃ v, v<m ∧ RollHit (9*m+2) (9*v+2) := by
  by_contra! hn
  apply K l b₀ s H _ hr hf hv (x:=9*m+2)
  exact ⟨RollHit.refl _,fun v hv => by
    by_contra! he
    exact hn v he hv⟩

theorem shadow_drop {d e b g c m h q w n r u k : ℕ}
    (l : ShadowLoop g) (b₀ : ShadowLeg d e b g c)
    (s : ShadowGate (2*h+1) (h+1) 1 g c q w)
    (H : SevenData m (7*(n+1)+d) u h k)
    (hr : 0<r) (hv : 3^r ∣ 2^(22*n+e)*u-(b-1))
    (hf : 2^r*(2^(22*n+e)*u-(b-1)) ≤ 3^r*(3*m)) :
    ∃ v, v<m ∧ RollHit (9*m+2) (9*v+2) :=
  shadow_drop_of shadow_roll l b₀ s H hr hv hf

theorem shadow_alt_of (N : type_of% @shadow_pay) (E : type_of% @alt_entry)
    (G : type_of% @alt_gate) {d e b g c m q w x z n r u k : ℕ}
    (l : ShadowLoop g) (b₀ : ShadowLeg d e b g c)
    (s : ShadowGate (2*m+1) (m-1) 7 g c q w)
    (h : AltData x z (7*(n+1)+d) u m k)
    (hr : 0<r) (hv : 3^r ∣ 2^(22*n+e)*u-(b-1))
    (hf : 2^r*(2^(22*n+e)*u-(b-1)) ≤ 3^r*x) : AltVia x z := by
  have hk : 9^(7*(n+1)+d)*u=2^(2*m+1)*k+7 := by
    rw [pow_succ',pow_mul 2 2]
    exact h.link
  obtain ⟨a,ha,hx,he,_⟩ := N l b₀ s h.pos hk hr hv hf
  obtain ⟨hw,hp⟩ := E h
  have hh : AltVia x (3^(m-1)*k-1) := AltVia.arrive ⟨a,ha,hx,_,he⟩
  have h₁ : 0<k := by have := h.odd;omega
  have hlow := h.low
  have ht : 3≤3^(m-1) := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 1≤m-1)
  have hA := Nat.mul_le_mul ht h₁
  have ho (i : ℕ) : 3^i*k%2=1 := by
    induction i with
    | zero => simpa using h.odd
    | succ i ih => rw [pow_succ',mul_assoc];omega
  have hb : 3^m*k=3*(3^(m-1)*k) := by rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤m)]
  rw [hb] at hp hw
  exact (G (by omega) (ho _) hh hp).back ⟨_,0,hw⟩

theorem shadow_alt {d e b g c m q w x z n r u k : ℕ}
    (l : ShadowLoop g) (b₀ : ShadowLeg d e b g c)
    (s : ShadowGate (2*m+1) (m-1) 7 g c q w)
    (h : AltData x z (7*(n+1)+d) u m k)
    (hr : 0<r) (hv : 3^r ∣ 2^(22*n+e)*u-(b-1))
    (hf : 2^r*(2^(22*n+e)*u-(b-1)) ≤ 3^r*x) : AltVia x z :=
  shadow_alt_of shadow_pay alt_entry alt_gate l b₀ s h hr hv hf

end
end Coverage.RayAttack.Runaway

