import Coverage.TrioPulseCost

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- An already paid earlier source removes the additive rounding term. -/
theorem pulse_paid_of (Arg0 : type_of% @pulse_low) {x h r l d D b c : ℕ} (hh : 0<h) (hx : 2^(h+r)*d≤x)
    (hc : 2^D=3^h*c+1) (hb : 3^(h+l)*d=2^D*b+1) (ht : 3^l≤2^(D+r)) :
    ∃ a, 0<a ∧ a<x ∧ F h a=b := by
  obtain ⟨u,a,_,hu,ha,he,hi⟩ := Arg0 hh hc hb
  have hl : c<2^D := by
    have := Nat.le_mul_of_pos_left c (by positivity : 0<3^h)
    omega
  have hg := Nat.mul_le_mul_right d ht
  rw [pow_add,mul_assoc] at hg
  have hm : u<2^r*d+1 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^D)
    rw [mul_add,mul_one]
    omega
  have hp := Nat.mul_le_mul_left (2^h) (by omega : u≤2^r*d)
  rw [pow_add,mul_assoc] at hx
  exact ⟨a,ha,by omega,hi⟩

theorem pulse_paid {x h r l d D b c : ℕ} (hh : 0<h) (hx : 2^(h+r)*d≤x)
    (hc : 2^D=3^h*c+1) (hb : 3^(h+l)*d=2^D*b+1) (ht : 3^l≤2^(D+r)) :
    ∃ a, 0<a ∧ a<x ∧ F h a=b :=
  pulse_paid_of pulse_low hh hx hc hb ht

theorem RollTower.pulse_of (Arg0 : type_of% @pulse_paid) {x w k d h r p b c : ℕ} (h₀ : RollTower x w k d)
    (hh : 0<h) (hk : k=h+r) (hc : 2^(2+p)=3^h*c+1)
    (hb : 9*w+2=2^p*b) (ht : 3^(r+2)≤2^(2+p+r)) :
    ∃ a, 0<a ∧ a<x ∧ F p (9*w+2)=b ∧ F h a=b ∧ RollHit x a := by
  have hs : 3^(h+(r+2))*d=2^(2+p)*b+1 := by
    rw [←add_assoc,←hk,add_comm k 2,pow_add,pow_add,mul_assoc,mul_assoc,
      h₀.top.symm,←hb,show (3:ℕ)^2=9 by decide,show (2:ℕ)^2=4 by decide]
    omega
  have hp := h₀.price
  rw [hk] at hp
  obtain ⟨a,ha,hl,hi⟩ := Arg0 hh hp hc hs ht
  have hg : F p (9*w+2)=b := by rw [hb,fan_halve]
  exact ⟨a,ha,hl,hg,hi,h₀.active.trans ⟨p,h,hg.trans hi.symm⟩⟩

theorem RollTower.pulse {x w k d h r p b c : ℕ} (h₀ : RollTower x w k d)
    (hh : 0<h) (hk : k=h+r) (hc : 2^(2+p)=3^h*c+1)
    (hb : 9*w+2=2^p*b) (ht : 3^(r+2)≤2^(2+p+r)) :
    ∃ a, 0<a ∧ a<x ∧ F p (9*w+2)=b ∧ F h a=b ∧ RollHit x a :=
  RollTower.pulse_of pulse_paid h₀ hh hk hc hb ht

theorem RollTower.pulse_bound_of (Arg0 : type_of% @RollTower.pulse) {x w k d h r p b c : ℕ} (h₀ : RollTower x w k d)
    (hx : LeastBad x) (hh : 0<h) (hk : k=h+r) (hc : 2^(2+p)=3^h*c+1)
    (hb : 9*w+2=2^p*b) : 2^(2+p+r)<3^(r+2) := by
  by_contra! ht
  obtain ⟨a,_,ha,_,_,hi⟩ := (Arg0 h₀) hh hk hc hb ht
  exact ha.not_ge (hx.2 _ (hi.bad hx.1))

theorem RollTower.pulse_bound {x w k d h r p b c : ℕ} (h₀ : RollTower x w k d)
    (hx : LeastBad x) (hh : 0<h) (hk : k=h+r) (hc : 2^(2+p)=3^h*c+1)
    (hb : 9*w+2=2^p*b) : 2^(2+p+r)<3^(r+2) :=
  RollTower.pulse_bound_of RollTower.pulse h₀ hx hh hk hc hb

end
end Coverage.GcdAttack.Trio

