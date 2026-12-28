import Coverage.FlankHighClock

namespace Coverage.CoprimeAttack.FlankHigh
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
open Coverage.Direct Coverage.GcdAttack.Trio
noncomputable section


theorem high_term (a t : ℕ) (ht : F t a=1) : a≤2^t := by
  induction t generalizing a with
  | zero => change a=1 at ht;omega
  | succ t ih =>
    have h : T a≤2^t := ih (T a) ht
    rw [pow_succ]
    unfold T at h
    split at h <;> omega

theorem high_odd_term_of (B : type_of% @high_term) (C : type_of% @high_half)
    {s d t : ℕ} (hd : d%2=1) (h₀ : 1<d) (ht : F t (2^s*d)=1) :
    s<t ∧ 3*d+1≤2^(t-s) := by
  have hs : s<t := by
    by_contra! hn
    have ha := B _ _ ht
    have hb := Nat.pow_le_pow_right (by decide : 0<2) hn
    have hc : 2^s*d≤2^s*1 := by rw [mul_one];exact ha.trans hb
    have := Nat.le_of_mul_le_mul_left hc (by positivity)
    omega
  have he : F (t-s) d=1 := by
    rw [←C s d,←addF,Nat.add_sub_of_le hs.le,ht]
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 1≤t-s by omega)
  rw [hu,addF] at he
  have h := B _ _ he
  change T d≤2^u at h
  rw [hu,pow_add]
  unfold T at h
  split at h <;> omega

theorem high_odd_term {s d t : ℕ} (hd : d%2=1) (h₀ : 1<d) (ht : F t (2^s*d)=1) :
    s<t ∧ 3*d+1≤2^(t-s) := high_odd_term_of high_term high_half hd h₀ ht

theorem high_weight_of (A : type_of% @high_core) (B : type_of% @high_expose)
    {x v g L s d r u k : ℕ} (p : Meter x v g L)
    (hx : RollHit x (2^s*d-1)) (hd : d=3^r*u)
    (hm : u%3≠0) (hk : F k u=1) : L≤s+r+k := by
  have hu : 0<u := by omega
  have hd0 : 0<d := by rw [hd];positivity
  have he : 3^s*d-1+1=3^(s+r)*u := by
    have h : 0<3^s*d := by positivity
    rw [Nat.sub_add_cancel h,pow_add,mul_assoc,←hd]
  exact A p (B hd0 hx) hm he hk

theorem high_weight {x v g L s d r u k : ℕ} (p : Meter x v g L)
    (hx : RollHit x (2^s*d-1)) (hd : d=3^r*u)
    (hm : u%3≠0) (hk : F k u=1) : L≤s+r+k :=
  high_weight_of high_core high_expose p hx hd hm hk

/-- The low source must be paid with real clocks, even if it is smaller. -/
theorem high_power_of (A : type_of% @high_weight) (B : type_of% @high_odd_term)
    {x v g L s d t r u k : ℕ} (p : Meter x v g L)
    (hx : RollHit x (2^s*d-1)) (ht : F t (2^s*d)=1)
    (ho : d%2=1) (hd : d=3^r*u) (hr : 1≤r)
    (hm : u%3≠0) (hk : F k u=1) (hc : 2^(r+k)≤3^(r+1)*u+1) : L≤t := by
  have hd0 : 3≤d := by
    rw [hd]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) hr) (by omega : 1≤u)
  obtain ⟨hs,hb⟩ := B ho (by omega : 1<d) ht
  rw [pow_succ',mul_assoc,←hd] at hc
  have hj := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hc.trans hb)
  have := A p hx hd hm hk
  omega

theorem high_power {x v g L s d t r u k : ℕ} (p : Meter x v g L)
    (hx : RollHit x (2^s*d-1)) (ht : F t (2^s*d)=1)
    (ho : d%2=1) (hd : d=3^r*u) (hr : 1≤r)
    (hm : u%3≠0) (hk : F k u=1) (hc : 2^(r+k)≤3^(r+1)*u+1) : L≤t :=
  high_power_of high_weight high_odd_term p hx ht ho hd hr hm hk hc

end
end Coverage.CoprimeAttack.FlankHigh

