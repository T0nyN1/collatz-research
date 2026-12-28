import Coverage.TrioPulseSeed

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem pulse_active_of (Arg0 : type_of% @pulse_low) {x h l d D b c : ℕ} (hh : 0<h) (hc : 2^D=3^h*c+1)
    (hb : 3^(h+l)*d=2^D*b+1) (hg : RollHit x b) :
    ∃ a, 0<a ∧ F h a=b ∧ RollHit x a ∧ (a<x ↔ 2^h*(3^l*d+c)≤2^D*x) := by
  obtain ⟨u,a,_,hu,ha,he,ht⟩ := Arg0 hh hc hb
  refine ⟨a,ha,ht,hg.trans ⟨0,h,ht.symm⟩,?_⟩
  rw [←hu,mul_left_comm,←he]
  exact ⟨fun hh => Nat.mul_le_mul_left _ hh,
    fun hh => Nat.le_of_mul_le_mul_left hh (by positivity)⟩

theorem pulse_active {x h l d D b c : ℕ} (hh : 0<h) (hc : 2^D=3^h*c+1)
    (hb : 3^(h+l)*d=2^D*b+1) (hg : RollHit x b) :
    ∃ a, 0<a ∧ F h a=b ∧ RollHit x a ∧ (a<x ↔ 2^h*(3^l*d+c)≤2^D*x) :=
  pulse_active_of pulse_low hh hc hb hg

theorem pulse_exact_of (Arg0 : type_of% @pulse_high) (Arg1 : type_of% @pulse_low) {x h r d D b c : ℕ} (hh : 0<h) (hx : x+1=2^(h+r)*d)
    (hD : 2≤D) (hc : 2^D=3^h*c+1) (hb : 3^(h+r+1)*d=2^D*b+1) :
    ∃ u a, 0<a ∧ a+1=2^h*u ∧ F (h+r+D) x=b ∧ F h a=b ∧
      (a<x ↔ 3^(r+1)*d+c<2^(D+r)*d) := by
  have hg := (Arg0 hx hD hb).1
  rw [add_assoc h r 1] at hb
  obtain ⟨u,a,_,hu,ha,he,ht⟩ := Arg1 hh hc hb
  refine ⟨u,a,ha,he,hg,ht,?_⟩
  rw [←hu,pow_add,mul_assoc]
  rw [pow_add,mul_assoc] at hx
  constructor
  · intro hi
    have hw : 2^h*u<2^h*(2^r*d) := by omega
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_mul_lt_mul_left hw) (by positivity)
  · intro hi
    have hw : 2^h*u<2^h*(2^r*d) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_of_mul_lt_mul_left hi) (by positivity)
    omega

theorem pulse_exact {x h r d D b c : ℕ} (hh : 0<h) (hx : x+1=2^(h+r)*d)
    (hD : 2≤D) (hc : 2^D=3^h*c+1) (hb : 3^(h+r+1)*d=2^D*b+1) :
    ∃ u a, 0<a ∧ a+1=2^h*u ∧ F (h+r+D) x=b ∧ F h a=b ∧
      (a<x ↔ 3^(r+1)*d+c<2^(D+r)*d) :=
  pulse_exact_of pulse_high pulse_low hh hx hD hc hb

theorem pulse_budget {h l r d D c : ℕ} (hd : 0<d) (hc : 2^D=3^h*c+1)
    (ht : 3^l+2^D≤2^(D+r)) : 3^l*d+c<2^(D+r)*d := by
  have hc' : c<2^D := by
    have := Nat.le_mul_of_pos_left c (by positivity : 0<3^h)
    omega
  have hm := Nat.mul_le_mul_right d ht
  rw [add_mul] at hm
  have hl := Nat.le_mul_of_pos_right (2^D) hd
  omega

theorem pulse_drop_of (Arg0 : type_of% @pulse_exact) (Arg1 : type_of% @pulse_budget) {x h r d D b c : ℕ} (hh : 0<h) (hx : x+1=2^(h+r)*d)
    (hD : 2≤D) (hc : 2^D=3^h*c+1) (hb : 3^(h+r+1)*d=2^D*b+1)
    (ht : 3^(r+1)+2^D≤2^(D+r)) :
    ∃ a, 0<a ∧ a<x ∧ F (h+r+D) x=b ∧ F h a=b := by
  have hd : 0<d := by
    by_contra! hl
    rw [show d=0 by omega,mul_zero] at hx
    omega
  obtain ⟨_,a,ha,_,hg,he,hi⟩ := Arg0 hh hx hD hc hb
  exact ⟨a,ha,hi.mpr (Arg1 hd hc ht),hg,he⟩

theorem pulse_drop {x h r d D b c : ℕ} (hh : 0<h) (hx : x+1=2^(h+r)*d)
    (hD : 2≤D) (hc : 2^D=3^h*c+1) (hb : 3^(h+r+1)*d=2^D*b+1)
    (ht : 3^(r+1)+2^D≤2^(D+r)) :
    ∃ a, 0<a ∧ a<x ∧ F (h+r+D) x=b ∧ F h a=b :=
  pulse_drop_of pulse_exact pulse_budget hh hx hD hc hb ht

end
end Coverage.GcdAttack.Trio

