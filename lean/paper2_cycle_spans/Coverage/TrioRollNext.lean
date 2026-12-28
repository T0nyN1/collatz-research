import Coverage.TrioRollLimit

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem RollBase.one_next_of (Arg0 : type_of% @roll_one_return) (Arg1 : type_of% @RollBase.one_class) (Arg2 : type_of% @RollBase.one_tower) (Arg3 : type_of% @RollTower.residue) (Arg4 : type_of% @RollBase.limit) {x m : ℕ} (h : RollBase x m) (hx : LeastBad x)
    (hc : m%4=1) :
    ∃ r w k d, FirstEven (9*(m/4)+2) r ∧ F (r+4) (9*m+2)=9*w+2 ∧
      m<w ∧ w%9=2 ∧ RollLimit x m w ∧ RollTower x w k d ∧
      3*m+1=2^(r+2)*d ∧
      ((x=3*m ∧ 2≤r ∧ m%16=5 ∧ k=r+1 ∧ 81*m+11≤64*w) ∨
       (6*m+1<2*x ∧ k=r+2 ∧ 27*m+5≤16*w ∧
        ((r=0 ∧ m%16=1) ∨ (r=1 ∧ m%32=29) ∨ (2≤r ∧ m%16=5)))) := by
  obtain ⟨u,hu⟩ : ∃ u, m=4*u+1 := ⟨m/4,by omega⟩
  subst m
  obtain ⟨r,hr⟩ := first_even (9*u+2)
  obtain ⟨k,d,hd,ht,hk⟩ := (Arg2 h) hx hr
  obtain ⟨_,hw,hg⟩ := (Arg1 h) hx hr
  refine ⟨r,_,k,d,by rwa [show (4*u+1)/4=u by omega],(Arg0 hr).1,hw,
    (Arg3 ht),(Arg4 h) hx ht.active,ht,?_,?_⟩
  · rw [pow_succ' 2 (r+1),mul_assoc,pow_succ',mul_assoc,←hd]
    omega
  omega

theorem RollBase.one_next {x m : ℕ} (h : RollBase x m) (hx : LeastBad x)
    (hc : m%4=1) :
    ∃ r w k d, FirstEven (9*(m/4)+2) r ∧ F (r+4) (9*m+2)=9*w+2 ∧
      m<w ∧ w%9=2 ∧ RollLimit x m w ∧ RollTower x w k d ∧
      3*m+1=2^(r+2)*d ∧
      ((x=3*m ∧ 2≤r ∧ m%16=5 ∧ k=r+1 ∧ 81*m+11≤64*w) ∨
       (6*m+1<2*x ∧ k=r+2 ∧ 27*m+5≤16*w ∧
        ((r=0 ∧ m%16=1) ∨ (r=1 ∧ m%32=29) ∨ (2≤r ∧ m%16=5)))) :=
  RollBase.one_next_of roll_one_return RollBase.one_class RollBase.one_tower RollTower.residue RollBase.limit h hx hc

theorem RollBase.one_large {x m : ℕ} (h : RollBase x m) (hx : LeastBad x) (hc : m%4=1) :
    5≤m := by
  by_contra! hi
  have hh := h.hit.bad hx.1
  rw [show m=1 by omega] at hh
  have hb : 5≤F 8 11 := bad_large (hh.along 8)
  exact (by decide : ¬5≤F 8 11) hb

theorem RollLimit.near {x m v : ℕ} (h : RollLimit x m v) (hx : 3*m≤x) (hv : 3*v<4*m) :
    v%2=1 ∧ v%8≠3 ∧ v%16≠9 := by
  have h₁ := h.four
  have h₂ := h.two
  have h₃ := h.three
  have h₄ := h.nine
  omega

theorem RollBase.one_zero_exit_of (Arg0 : type_of% @RollBase.one_large) (Arg1 : type_of% @RollBase.range) (Arg2 : type_of% @RollBase.limit) (Arg3 : type_of% @RollBase.limit_scaled) (Arg4 : type_of% @RollLimit.near) {x m w : ℕ} (h : RollBase x m) (hx : LeastBad x)
    (hc : m%4=1) (hg : RollHit x (9*w+2)) (hw : 16*w=27*m+5) :
    w%4≠2 ∧ w%8≠3 ∧ w%16≠9 ∧
    (w%4=0 → w%8=4 ∧ (3*(w/4))%8≠3 ∧ (3*(w/4))%16≠9) := by
  have hm := (Arg0 h) hx hc
  have hl := ((Arg1 h) hx).2.2.1
  have hh := (Arg2 h) hx hg
  refine ⟨fun he => ?_,fun he => ?_,fun he => ?_,?_⟩
  · linarith only [hh.two he,hw,hm,hl]
  · linarith only [hh.three he,hw,hm]
  · linarith only [hh.nine he,hw,hm]
  intro he
  have ht : w=4^1*(w/4) := by norm_num;omega
  rw [ht] at hg
  have hf := (Arg3 h) hx hg
  norm_num at hf
  have hw' : w=4*(w/4) := by omega
  obtain ⟨ho,ha⟩ := (Arg4 hf) hl (by linarith only [hw,hw',hm])
  exact ⟨by clear hw;omega,ha⟩

theorem RollBase.one_zero_exit {x m w : ℕ} (h : RollBase x m) (hx : LeastBad x)
    (hc : m%4=1) (hg : RollHit x (9*w+2)) (hw : 16*w=27*m+5) :
    w%4≠2 ∧ w%8≠3 ∧ w%16≠9 ∧
    (w%4=0 → w%8=4 ∧ (3*(w/4))%8≠3 ∧ (3*(w/4))%16≠9) :=
  RollBase.one_zero_exit_of RollBase.one_large RollBase.range RollBase.limit RollBase.limit_scaled RollLimit.near h hx hc hg hw

theorem RollBase.one_first_exit_of (Arg0 : type_of% @RollBase.one_large) (Arg1 : type_of% @RollBase.range) (Arg2 : type_of% @RollBase.limit) (Arg3 : type_of% @RollBase.half_force) (Arg4 : type_of% @RollLimit.near) {x m w : ℕ} (h : RollBase x m) (hx : LeastBad x)
    (hc : m%4=1) (hg : RollHit x (9*w+2)) (hw : 32*w=81*m+19) :
    w%8≠3 ∧ (w%4=2 → (w/2)%8≠3 ∧ (w/2)%16≠9) := by
  have hm := (Arg0 h) hx hc
  have hl := ((Arg1 h) hx).2.2.1
  refine ⟨fun he => ?_,?_⟩
  · linarith only [((Arg2 h) hx hg).three he,hw,hm]
  intro he
  let t := w/2
  have ht : w=2*t := by unfold t;omega
  rw [ht] at hg
  have hf := (Arg2 h) hx ((Arg3 h) hx (by omega) hg
    (Or.inl (by linarith only [ht,hw,hm])))
  exact ((Arg4 hf) hl (by linarith only [ht,hw,hm])).2

theorem RollBase.one_first_exit {x m w : ℕ} (h : RollBase x m) (hx : LeastBad x)
    (hc : m%4=1) (hg : RollHit x (9*w+2)) (hw : 32*w=81*m+19) :
    w%8≠3 ∧ (w%4=2 → (w/2)%8≠3 ∧ (w/2)%16≠9) :=
  RollBase.one_first_exit_of RollBase.one_large RollBase.range RollBase.limit RollBase.half_force RollLimit.near h hx hc hg hw

theorem RollBase.one_short_exit_of (Arg0 : type_of% @RollBase.one_large) (Arg1 : type_of% @RollBase.range) (Arg2 : type_of% @RollBase.limit) (Arg3 : type_of% @RollLimit.near) {x m w : ℕ} (h : RollBase x m) (hx : LeastBad x)
    (hc : m%4=1) (hg : RollHit x (9*w+2)) :
    (64*w=81*m+11 → w%2=1 ∧ w%8≠3 ∧ w%16≠9) ∧
    (128*w=243*m+49 → w%4≠2 ∧ w%8≠3) := by
  have hm := (Arg0 h) hx hc
  have hl := ((Arg1 h) hx).2.2.1
  have hh := (Arg2 h) hx hg
  constructor
  · intro hw
    exact (Arg3 hh) hl (by linarith only [hw,hm])
  intro hw
  refine ⟨fun he => ?_,fun he => ?_⟩
  · linarith only [hh.two he,hw,hm,hl]
  linarith only [hh.three he,hw,hm]

theorem RollBase.one_short_exit {x m w : ℕ} (h : RollBase x m) (hx : LeastBad x)
    (hc : m%4=1) (hg : RollHit x (9*w+2)) :
    (64*w=81*m+11 → w%2=1 ∧ w%8≠3 ∧ w%16≠9) ∧
    (128*w=243*m+49 → w%4≠2 ∧ w%8≠3) :=
  RollBase.one_short_exit_of RollBase.one_large RollBase.range RollBase.limit RollLimit.near h hx hc hg

end
end Coverage.GcdAttack.Trio

