import Coverage.TrioRatioSeed

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section


theorem ratio_five_of (Arg0 : type_of% @ratio_large) (Arg1 : type_of% @first_fork) (Arg2 : type_of% @flow_order_even) {b r : ℕ} (hf : ¬RollHit (3*b) b) (hb : b%8=5)
    (hr : FirstEven (3*b) r) (he : F r (3*b)%4=0) : RatioPair b (b/4) 2 := by
  have hh := Arg0 hf
  have ha : F 1 (3*b/2)=9*(b/4)+2 := by
    change T (3*b/2)=_
    unfold T
    split_ifs <;> omega
  obtain ⟨_,hg⟩ := (Arg1 (by omega : 1<3*b) (by omega) hr).2.resolve_right
    (by intro e;have := e.1;omega)
  rw [add_comm r 1,addF 1 r,ha] at hg
  have hl : F (2+1) b=F 1 (b/4) := by
    change T (T (T b))=T (b/4)
    unfold T
    split_ifs <;> omega
  refine Or.inl ⟨⟨r,by rw [hg,add_comm],?_⟩,⟨1,hl,?_⟩⟩
  · rw [hg]
    exact Arg2 (by omega) hr
  change 2<T (b/4)
  unfold T
  split_ifs <;> omega

theorem ratio_five {b r : ℕ} (hf : ¬RollHit (3*b) b) (hb : b%8=5)
    (hr : FirstEven (3*b) r) (he : F r (3*b)%4=0) : RatioPair b (b/4) 2 :=
  ratio_five_of ratio_large first_fork flow_order_even hf hb hr he

theorem ratio_seven_of (Arg0 : type_of% @ratio_large) (Arg1 : type_of% @ratio_flip) {b : ℕ} (hf : ¬RollHit (3*b) b) (hb : b%8=7) :
    ∃ w t, 0<t ∧ RatioPair b w t := by
  have hh := Arg0 hf
  let D := 9*(b/8)+8
  have ha : F 3 (3*b)=D := by
    change T (T (T (3*b)))=_
    unfold D T
    split_ifs <;> omega
  have hl : F 3 b=3*D+2 := by
    change T (T (T b))=_
    unfold D T
    split_ifs <;> omega
  exact Arg1 hf (by unfold D;omega : 9≤D) (by rw [addF 3,ha]) hl

theorem ratio_seven {b : ℕ} (hf : ¬RollHit (3*b) b) (hb : b%8=7) :
    ∃ w t, 0<t ∧ RatioPair b w t :=
  ratio_seven_of ratio_large ratio_flip hf hb

theorem ratio_one_of (Arg0 : type_of% @alt_companion) (Arg1 : type_of% @ratio_flip) {b h d : ℕ} (hf : ¬RollHit (3*b) b) (hh : 2≤h)
    (ha : b=4^h*d+1) (hd : ¬4 ∣ d) : ∃ w t, 0<t ∧ RatioPair b w t := by
  have hi : F (2*h) (3*b)=3*(3^h*d)+2 := by
    rw [ha,show 3*(4^h*d+1)=4^h*(3*d)+3 by ring,Arg0 hh]
    ring
  have hl : F (2*h) b=3^h*d+1 := by rw [ha,alternating]
  by_cases ho : d%2=1
  · let w := 3^(h-1)*d
    have he : 3^h*d=3*w := by
      unfold w
      rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤h)]
    have hw : 3≤w := by
      have hp := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 1≤h-1)
      simpa using Nat.mul_le_mul hp (by omega : 1≤d)
    have hx : w%2=1 := by unfold w;rw [Nat.mul_mod,ho,Nat.pow_mod];norm_num
    rw [he] at hi hl
    refine ⟨w,2*h,by omega,Or.inl ⟨⟨0,?_,?_⟩,⟨1,?_,?_⟩⟩⟩
    · change F (2*h) (3*b)=9*w+2
      omega
    · change 2<9*w+2
      omega
    · rw [addF (2*h),hl]
      change T (3*w+1)=T w
      unfold T
      split_ifs <;> omega
    change 2<T w
    unfold T
    split_ifs <;> omega
  let D := 3^h*(d/2)
  have he : 3^h*d=2*D := by
    unfold D
    rw [mul_left_comm 2,mul_comm 2 (d/2),show d/2*2=d by omega]
  have hw : 9≤D := by
    have hp := Nat.pow_le_pow_right (by decide : 0<3) hh
    simpa using Nat.mul_le_mul hp (by omega : 1≤d/2)
  have hx : D%2=1 := by unfold D;rw [Nat.mul_mod,show d/2%2=1 by omega,Nat.pow_mod];norm_num
  rw [he] at hi hl
  apply Arg1 (n:=2*h+1) hf hw
  · rw [addF (2*h+1),addF (2*h),hi]
    change T (T (3*(2*D)+2))=T D
    unfold T
    split_ifs <;> omega
  rw [addF (2*h),hl]
  change T (2*D+1)=_
  unfold T
  split_ifs <;> omega

theorem ratio_one {b h d : ℕ} (hf : ¬RollHit (3*b) b) (hh : 2≤h)
    (ha : b=4^h*d+1) (hd : ¬4 ∣ d) : ∃ w t, 0<t ∧ RatioPair b w t :=
  ratio_one_of alt_companion ratio_flip hf hh ha hd

end
end Coverage.GcdAttack.Trio

