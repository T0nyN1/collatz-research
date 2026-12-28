import Coverage.TrioRollFloor

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- Strip any available power of three in the original source, not a moving budget. -/
theorem roll_third_hit {v k b : ℕ} (he : 4*v+1=3^k*b) :
    ∃ a, 0<a ∧ a+1=2^(k+1)*b ∧ F (k+3) a=9*v+2 := by
  have hb : 0<b := by
    by_contra! hh
    rw [show b=0 by omega,mul_zero] at he
    omega
  have hp : 0<2^k*b := by positivity
  let a := 2^(k+1)*b-1
  have ha : a+1=2^(k+1)*b := by unfold a;rw [pow_succ',mul_assoc];omega
  have hh := (Guard.climb ha).1
  rw [pow_succ',mul_assoc,←he] at hh
  refine ⟨a,by rw [pow_succ',mul_assoc] at ha;omega,ha,?_⟩
  rw [show k+3=k+1+2 from rfl,addF (k+1) 2,show F (k+1) a=12*v+2 by omega]
  change T (T (12*v+2))=9*v+2
  unfold T
  split_ifs <;> omega

theorem RollBase.third_price_of (Arg0 : type_of% @roll_third_hit) (Arg1 : type_of% @RollBase.unit_floor) {x m v k b : ℕ} (h : RollBase x m) (hx : LeastBad x)
    (hv : RollHit x (9*v+2)) (he : 4*v+1=3^k*b) :
    ∃ a, x≤a ∧ a+1=2^(k+1)*b ∧ F (k+3) a=9*v+2 ∧
      (a%6=1 → 6*m+1≤a) := by
  obtain ⟨a,_,ha,ht⟩ := Arg0 he
  have hh : RollHit x a := hv.trans ⟨0,k+3,ht.symm⟩
  exact ⟨a,hx.2 _ (hh.bad hx.1),ha,ht,(Arg1 h) hh⟩

theorem RollBase.third_price {x m v k b : ℕ} (h : RollBase x m) (hx : LeastBad x)
    (hv : RollHit x (9*v+2)) (he : 4*v+1=3^k*b) :
    ∃ a, x≤a ∧ a+1=2^(k+1)*b ∧ F (k+3) a=9*v+2 ∧
      (a%6=1 → 6*m+1≤a) :=
  RollBase.third_price_of roll_third_hit RollBase.unit_floor h hx hv he

theorem RollBase.no_high_third_of (Arg0 : type_of% @RollBase.third_price) (Arg1 : type_of% @RollBase.range) {x m : ℕ} (h : RollBase x m) (hx : LeastBad x) :
    (4*m+1)%27≠0 := by
  intro hf
  have he : 4*m+1=3^3*((4*m+1)/27) := by norm_num;omega
  obtain ⟨a,hg,ha,_⟩ := (Arg0 h) hx h.hit he
  have hl := ((Arg1 h) hx).2.2.1
  norm_num at ha
  omega

theorem RollBase.no_high_third {x m : ℕ} (h : RollBase x m) (hx : LeastBad x) :
    (4*m+1)%27≠0 :=
  RollBase.no_high_third_of RollBase.third_price RollBase.range h hx

theorem RollBase.third_class_of (Arg0 : type_of% @RollBase.third_price) (Arg1 : type_of% @RollBase.no_high_third) (Arg2 : type_of% @RollBase.range) {x m : ℕ} (h : RollBase x m) (hx : LeastBad x) (hc : m%3=2) :
    x%6=3 ∧ ((m%9=5 ∧ 3*x≤16*m+1) ∨ (m%27=11 ∧ 9*x+1≤32*m)) := by
  have he : 4*m+1=3^1*((4*m+1)/3) := by norm_num;omega
  obtain ⟨a,hg,ha,_,hl⟩ := (Arg0 h) hx h.hit he
  obtain ⟨_,_,_,_,ho,_⟩ := (Arg2 h) hx
  norm_num at ha
  have hs : a%6≠1 := by intro ht;have := hl ht;omega
  refine ⟨by omega,?_⟩
  by_cases hf : (4*m+1)%9=0
  · have hh : 4*m+1=3^2*((4*m+1)/9) := by norm_num;omega
    obtain ⟨b,hj,hb,_,hu⟩ := (Arg0 h) hx h.hit hh
    norm_num at hb
    have ht : b%6≠1 := by intro ht;have := hu ht;omega
    have hd := (Arg1 h) hx
    right
    omega
  left
  omega

theorem RollBase.third_class {x m : ℕ} (h : RollBase x m) (hx : LeastBad x) (hc : m%3=2) :
    x%6=3 ∧ ((m%9=5 ∧ 3*x≤16*m+1) ∨ (m%27=11 ∧ 9*x+1≤32*m)) :=
  RollBase.third_class_of RollBase.third_price RollBase.no_high_third RollBase.range h hx hc

end
end Coverage.GcdAttack.Trio

