import Coverage.TrioRollTower

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem roll_scale_four (j t : ℕ) : F (2*j) (9*(4^j*t)+2)=9*(3^j*t)+2 := by
  induction j generalizing t with
  | zero => simp [F]
  | succ j ih =>
    have step (b : ℕ) : F 2 (9*(4*b)+2)=9*(3*b)+2 := by
      change T (T (9*(4*b)+2))=9*(3*b)+2
      unfold T
      split_ifs <;> omega
    rw [Nat.mul_succ,add_comm _ 2,addF 2 (2*j),pow_succ' 4,mul_assoc,step,
      mul_left_comm 3 (4^j),ih,pow_succ 3,mul_assoc]

theorem roll_odd_triple_of (Arg0 : type_of% @first_fork) {t : ℕ} (ho : t%2=1) :
    RollHit (9*(2*t)+2) (3*t) ∧
      (RollHit (3*t) (9*t+2) ∨
       (t%4=1 ∧ RollHit (3*t) (9*(t/4)+2)) ∨
       (t%4=3 ∧ RollHit (3*t) (t/2))) := by
  constructor
  · refine ⟨2,1,?_⟩
    change T (T (9*(2*t)+2))=T (3*t)
    unfold T
    split_ifs <;> omega
  obtain ⟨r,hr⟩ := first_even (3*t)
  rcases (Arg0 (by omega : 1<3*t) (by omega) hr).2 with ⟨_,hf⟩|⟨_,hf⟩
  · right
    have hn : RollHit (3*t) (3*t/2) := ⟨r+2,r+1,hf.symm⟩
    by_cases he : t%4=1
    · left
      refine ⟨he,hn.trans ⟨1,0,?_⟩⟩
      change T (3*t/2)=9*(t/4)+2
      unfold T
      split_ifs <;> omega
    right
    refine ⟨by omega,hn.trans ⟨1,1,?_⟩⟩
    change T (3*t/2)=T (t/2)
    unfold T
    split_ifs <;> omega
  left
  have hn : RollHit (3*t) (2*(3*t)+1) := ⟨r+2,r+3,hf.symm⟩
  refine hn.trans ⟨1,0,?_⟩
  change T (2*(3*t)+1)=9*t+2
  unfold T
  split_ifs <;> omega

theorem roll_odd_triple {t : ℕ} (ho : t%2=1) :
    RollHit (9*(2*t)+2) (3*t) ∧
      (RollHit (3*t) (9*t+2) ∨
       (t%4=1 ∧ RollHit (3*t) (9*(t/4)+2)) ∨
       (t%4=3 ∧ RollHit (3*t) (t/2))) :=
  roll_odd_triple_of first_fork ho

theorem RollBase.half_class_of (Arg0 : type_of% @roll_odd_triple) {x m t : ℕ} (h : RollBase x m) (hx : LeastBad x) (ho : t%2=1)
    (hg : RollHit x (9*(2*t)+2)) :
    x≤3*t ∧ (RollHit x (9*t+2) ∨
      (t%4=1 ∧ 4*m+1≤t ∧ RollHit x (9*(t/4)+2)) ∨
      (t%4=3 ∧ 2*x+1≤t ∧ RollHit x (t/2))) := by
  obtain ⟨ha,hb⟩ := Arg0 ho
  have hc := hg.trans ha
  refine ⟨hx.2 _ (hc.bad hx.1),?_⟩
  rcases hb with hd|⟨he,hd⟩|⟨he,hd⟩
  · exact Or.inl (hc.trans hd)
  · have hh := hc.trans hd
    have := h.least _ hh
    exact Or.inr (Or.inl ⟨he,by omega,hh⟩)
  have hh := hc.trans hd
  have := hx.2 _ (hh.bad hx.1)
  exact Or.inr (Or.inr ⟨he,by omega,hh⟩)

theorem RollBase.half_class {x m t : ℕ} (h : RollBase x m) (hx : LeastBad x) (ho : t%2=1)
    (hg : RollHit x (9*(2*t)+2)) :
    x≤3*t ∧ (RollHit x (9*t+2) ∨
      (t%4=1 ∧ 4*m+1≤t ∧ RollHit x (9*(t/4)+2)) ∨
      (t%4=3 ∧ 2*x+1≤t ∧ RollHit x (t/2))) :=
  RollBase.half_class_of roll_odd_triple h hx ho hg

theorem RollBase.half_force_of (Arg0 : type_of% @RollBase.range) (Arg1 : type_of% @RollBase.half_class) {x m t : ℕ} (h : RollBase x m) (hx : LeastBad x) (ho : t%2=1)
    (hg : RollHit x (9*(2*t)+2)) (hl : t≤4*m ∨ (t%4=3 ∧ t≤2*x)) :
    RollHit x (9*t+2) := by
  have hf := ((Arg0 h) hx).2.2.1
  exact ((Arg1 h) hx ho hg).2.resolve_right (by omega)

theorem RollBase.half_force {x m t : ℕ} (h : RollBase x m) (hx : LeastBad x) (ho : t%2=1)
    (hg : RollHit x (9*(2*t)+2)) (hl : t≤4*m ∨ (t%4=3 ∧ t≤2*x)) :
    RollHit x (9*t+2) :=
  RollBase.half_force_of RollBase.range RollBase.half_class h hx ho hg hl

end
end Coverage.GcdAttack.Trio

