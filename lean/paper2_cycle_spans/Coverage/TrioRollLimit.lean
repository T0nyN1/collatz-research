import Coverage.TrioRollAfter

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem roll_reduce_three_of (Arg0 : type_of% @roll_odd_three) {t : ℕ} (hc : t%8=3) :
    ∃ v, 8*v+1=3*t ∧ F 3 (9*t+2)=9*v+2 := by
  let u := t/4
  have he : t=4*u+3 := by unfold u;omega
  refine ⟨F 2 (2*u+1),?_,by rw [he];exact (Arg0 u).1⟩
  change 8*T (T (2*u+1))+1=3*t
  unfold T
  split_ifs <;> omega

theorem roll_reduce_three {t : ℕ} (hc : t%8=3) :
    ∃ v, 8*v+1=3*t ∧ F 3 (9*t+2)=9*v+2 :=
  roll_reduce_three_of roll_odd_three hc

theorem roll_reduce_nine_of (Arg0 : type_of% @roll_one_return) {t : ℕ} (hc : t%16=9) :
    ∃ v, 16*v+1=9*t ∧ F 4 (9*t+2)=9*v+2 := by
  let u := t/4
  have he : t=4*u+1 := by unfold u;omega
  have hr : FirstEven (9*u+2) 0 := by
    constructor
    · change (9*u+2)%2=0
      omega
    exact fun _ hi => by omega
  obtain ⟨ha,hb⟩ := Arg0 hr
  refine ⟨F (0+2) (9*u+2),?_,by rw [he];exact ha⟩
  rcases hb with ⟨_,hv,_⟩|⟨hv,_⟩
  · change 4*F (0+2) (9*u+2)=9*u+2 at hv
    omega
  change (9*u+2)%4=2 at hv
  omega

theorem roll_reduce_nine {t : ℕ} (hc : t%16=9) :
    ∃ v, 16*v+1=9*t ∧ F 4 (9*t+2)=9*v+2 :=
  roll_reduce_nine_of roll_one_return hc

theorem roll_reduce_thirteen_of (Arg0 : type_of% @roll_one_return) {t : ℕ} (hc : t%32=13) :
    ∃ v, 32*v=27*t+1 ∧ F 5 (9*t+2)=9*v+2 := by
  let u := t/4
  have he : t=4*u+1 := by unfold u;omega
  have hr : FirstEven (9*u+2) 1 := by
    constructor
    · change T (9*u+2)%2=0
      unfold T
      split_ifs <;> omega
    intro i hi
    rw [show i=0 by omega]
    change (9*u+2)%2=1
    omega
  obtain ⟨ha,hb⟩ := Arg0 hr
  refine ⟨F (1+2) (9*u+2),?_,by rw [he];exact ha⟩
  rcases hb with ⟨_,hv,_⟩|⟨hv,_⟩
  · change 4*F (1+2) (9*u+2)=T (9*u+2) at hv
    unfold T at hv
    split_ifs at hv <;> omega
  change T (9*u+2)%4=2 at hv
  unfold T at hv
  split_ifs at hv <;> omega

theorem roll_reduce_thirteen {t : ℕ} (hc : t%32=13) :
    ∃ v, 32*v=27*t+1 ∧ F 5 (9*t+2)=9*v+2 :=
  roll_reduce_thirteen_of roll_one_return hc

structure RollLimit (x m v : ℕ) : Prop where
  start : m≤v
  four : v%4=0 → 4*m≤3*v
  two : v%4=2 → 2*x≤3*v
  three : v%8=3 → 8*m+1≤3*v
  nine : v%16=9 → 16*m+1≤9*v
  thirteen : v%32=13 → 32*m≤27*v+1

theorem RollBase.limit_of (Arg0 : type_of% @roll_scale_four) (Arg1 : type_of% @RollBase.half_class) (Arg2 : type_of% @roll_reduce_three) (Arg3 : type_of% @roll_reduce_nine) (Arg4 : type_of% @roll_reduce_thirteen) {x m v : ℕ} (h : RollBase x m) (hx : LeastBad x)
    (hg : RollHit x (9*v+2)) : RollLimit x m v := by
  refine ⟨h.least _ hg,?_,?_,?_,?_,?_⟩
  · intro he
    have ht : v=4^1*(v/4) := by norm_num;omega
    have hh := Arg0 1 (v/4)
    rw [←ht] at hh
    have := h.least (3^1*(v/4)) (hg.trans ⟨2*1,0,hh⟩)
    norm_num at this
    omega
  · intro he
    let t := v/2
    have ht : v=2*t := by unfold t;omega
    rw [ht] at hg
    have := ((Arg1 h) hx (by omega) hg).1
    omega
  · intro he
    obtain ⟨z,hz,ht⟩ := Arg2 he
    have := h.least z (hg.trans ⟨3,0,ht⟩)
    omega
  · intro he
    obtain ⟨z,hz,ht⟩ := Arg3 he
    have := h.least z (hg.trans ⟨4,0,ht⟩)
    omega
  intro he
  obtain ⟨z,hz,ht⟩ := Arg4 he
  have := h.least z (hg.trans ⟨5,0,ht⟩)
  omega

theorem RollBase.limit {x m v : ℕ} (h : RollBase x m) (hx : LeastBad x)
    (hg : RollHit x (9*v+2)) : RollLimit x m v :=
  RollBase.limit_of roll_scale_four RollBase.half_class roll_reduce_three roll_reduce_nine roll_reduce_thirteen h hx hg

theorem RollBase.limit_scaled_of (Arg0 : type_of% @roll_scale_four) (Arg1 : type_of% @RollBase.limit) {x m v j : ℕ} (h : RollBase x m) (hx : LeastBad x)
    (hg : RollHit x (9*(4^j*v)+2)) : RollLimit x m (3^j*v) := by
  exact (Arg1 h) hx (hg.trans ⟨2*j,0,Arg0 j v⟩)

theorem RollBase.limit_scaled {x m v j : ℕ} (h : RollBase x m) (hx : LeastBad x)
    (hg : RollHit x (9*(4^j*v)+2)) : RollLimit x m (3^j*v) :=
  RollBase.limit_scaled_of roll_scale_four RollBase.limit h hx hg

theorem RollBase.limit_half_of (Arg0 : type_of% @roll_scale_four) (Arg1 : type_of% @RollBase.half_force) (Arg2 : type_of% @RollBase.limit) {x m v j : ℕ} (h : RollBase x m) (hx : LeastBad x)
    (hg : RollHit x (9*(4^j*(2*v))+2)) (ho : (3^j*v)%2=1)
    (hl : 3^j*v≤4*m ∨ ((3^j*v)%4=3 ∧ 3^j*v≤2*x)) : RollLimit x m (3^j*v) := by
  have hh : RollHit x (9*(2*(3^j*v))+2) := by
    rw [mul_left_comm 2 (3^j)]
    exact hg.trans ⟨2*j,0,Arg0 j (2*v)⟩
  exact (Arg2 h) hx ((Arg1 h) hx ho hh hl)

theorem RollBase.limit_half {x m v j : ℕ} (h : RollBase x m) (hx : LeastBad x)
    (hg : RollHit x (9*(4^j*(2*v))+2)) (ho : (3^j*v)%2=1)
    (hl : 3^j*v≤4*m ∨ ((3^j*v)%4=3 ∧ 3^j*v≤2*x)) : RollLimit x m (3^j*v) :=
  RollBase.limit_half_of roll_scale_four RollBase.half_force RollBase.limit h hx hg ho hl

end
end Coverage.GcdAttack.Trio

