import Coverage.TrioRollOdd

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem roll_one_top_of (Arg0 : type_of% @roll_odd_one) {u r : ℕ} (hr : FirstEven (9*u+2) r) :
    F (r+2) (9*(4*u+1)+2)=9*F r (9*u+2)+8 ∧
    F (r+2) (3*(4*u+1))=3*F r (9*u+2)+2 := by
  have hk : F 2 (3*(4*u+1))=3*(9*u+2)+2 := by
    change T (T (3*(4*u+1)))=3*(9*u+2)+2
    unfold T
    split_ifs <;> omega
  obtain ⟨d,hd⟩ := odd_power _ _ hr.2
  have hz := (Guard.climb hd).1
  have h9 : 9*(9*u+2)+8+1=2^r*(9*d) := by
    rw [mul_left_comm,←hd]
    omega
  have h3 : 3*(9*u+2)+2+1=2^r*(3*d) := by
    rw [mul_left_comm,←hd]
    omega
  have e9 := (Guard.climb h9).1
  have e3 := (Guard.climb h3).1
  rw [mul_left_comm,←hz] at e9 e3
  rw [add_comm r 2,addF 2 r,addF 2 r,(Arg0 u).1,hk]
  omega

theorem roll_one_top {u r : ℕ} (hr : FirstEven (9*u+2) r) :
    F (r+2) (9*(4*u+1)+2)=9*F r (9*u+2)+8 ∧
    F (r+2) (3*(4*u+1))=3*F r (9*u+2)+2 :=
  roll_one_top_of roll_odd_one hr

theorem roll_one_down {e : ℕ} (he : e%2=0) :
    F 2 (9*e+8)=9*F 2 e+2 ∧
    ((e%4=0 ∧ 4*F 2 e=e ∧ F 2 (3*e+2)=9*F 2 e+2) ∨
     (e%4=2 ∧ 4*F 2 e=3*e+2 ∧ F 2 (3*e+2)=F 2 e)) := by
  change T (T (9*e+8))=9*T (T e)+2 ∧
    ((e%4=0 ∧ 4*T (T e)=e ∧ T (T (3*e+2))=9*T (T e)+2) ∨
     (e%4=2 ∧ 4*T (T e)=3*e+2 ∧ T (T (3*e+2))=T (T e)))
  constructor
  · unfold T
    split_ifs <;> omega
  by_cases hh : e%4=0
  · left
    refine ⟨hh,?_⟩
    unfold T
    split_ifs <;> omega
  right
  refine ⟨by omega,?_⟩
  unfold T
  split_ifs <;> omega

theorem roll_one_return_of (Arg0 : type_of% @roll_one_top) (Arg1 : type_of% @roll_one_down) {u r : ℕ} (hr : FirstEven (9*u+2) r) :
    F (r+4) (9*(4*u+1)+2)=9*F (r+2) (9*u+2)+2 ∧
    ((F r (9*u+2)%4=0 ∧ 4*F (r+2) (9*u+2)=F r (9*u+2) ∧
      F (r+4) (3*(4*u+1))=9*F (r+2) (9*u+2)+2) ∨
     (F r (9*u+2)%4=2 ∧ 4*F (r+2) (9*u+2)=3*F r (9*u+2)+2 ∧
      F (r+4) (3*(4*u+1))=F (r+2) (9*u+2))) := by
  rw [show r+4=r+2+2 from rfl,addF (r+2) 2,addF (r+2) 2,
    (Arg0 hr).1,(Arg0 hr).2,addF r 2]
  exact Arg1 hr.1

theorem roll_one_return {u r : ℕ} (hr : FirstEven (9*u+2) r) :
    F (r+4) (9*(4*u+1)+2)=9*F (r+2) (9*u+2)+2 ∧
    ((F r (9*u+2)%4=0 ∧ 4*F (r+2) (9*u+2)=F r (9*u+2) ∧
      F (r+4) (3*(4*u+1))=9*F (r+2) (9*u+2)+2) ∨
     (F r (9*u+2)%4=2 ∧ 4*F (r+2) (9*u+2)=3*F r (9*u+2)+2 ∧
      F (r+4) (3*(4*u+1))=F (r+2) (9*u+2))) :=
  roll_one_return_of roll_one_top roll_one_down hr

theorem RollBase.one_fork_of (Arg0 : type_of% @RollBase.range) (Arg1 : type_of% @roll_one_return) {x u r : ℕ} (h : RollBase x (4*u+1)) (hx : LeastBad x)
    (hr : FirstEven (9*u+2) r) :
    4*u+1≤F (r+2) (9*u+2) ∧
    ((x=3*(4*u+1) ∧ F r (9*u+2)%4=0 ∧ 2≤r) ∨
     (3*(4*u+1)<x ∧ F r (9*u+2)%4=2)) := by
  obtain ⟨_,_,hl,_⟩ := (Arg0 h) hx
  obtain ⟨hf,hg⟩ := Arg1 hr
  have hn := h.hit.trans (show RollHit (9*(4*u+1)+2) (9*F (r+2) (9*u+2)+2)
    from ⟨r+4,0,hf⟩)
  have hw := h.least _ hn
  refine ⟨hw,?_⟩
  rcases hg with ⟨he,hh,hc⟩|⟨he,_,hc⟩
  · have hs : RollHit x (3*(4*u+1)) := hn.trans ⟨0,r+4,hc.symm⟩
    have hq := hx.2 _ (hs.bad hx.1)
    left
    refine ⟨by omega,he,?_⟩
    by_contra! hb
    interval_cases r
    · change 4*F (0+2) (9*u+2)=9*u+2 at hh
      omega
    change 4*F (1+2) (9*u+2)=T (9*u+2) at hh
    unfold T at hh
    split_ifs at hh <;> omega
  right
  refine ⟨?_,he⟩
  by_contra! hb
  have hs : RollHit x (9*u+2) := by
    rw [show x=3*(4*u+1) by omega]
    exact ⟨r+4,r+2,hc⟩
  have := h.least _ hs
  omega

theorem RollBase.one_fork {x u r : ℕ} (h : RollBase x (4*u+1)) (hx : LeastBad x)
    (hr : FirstEven (9*u+2) r) :
    4*u+1≤F (r+2) (9*u+2) ∧
    ((x=3*(4*u+1) ∧ F r (9*u+2)%4=0 ∧ 2≤r) ∨
     (3*(4*u+1)<x ∧ F r (9*u+2)%4=2)) :=
  RollBase.one_fork_of RollBase.range roll_one_return h hx hr

end
end Coverage.GcdAttack.Trio

