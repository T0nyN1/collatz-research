import Coverage.TrioRollOne

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem roll_long_even {u r : ℕ} (hr : FirstEven (9*u+2) r) (hh : 2≤r) :
    u%4=1 ∧ 9*(9*u+3)≤4*(F r (9*u+2)+1) ∧ F r (9*u+2)%3=2 := by
  obtain ⟨d,hd⟩ := odd_power _ _ hr.2
  have hz := (Guard.climb hd).1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [pow_add,show (2:ℕ)^2=4 by decide,mul_assoc] at hd
  rw [pow_add,show (3:ℕ)^2=9 by decide,mul_assoc] at hz
  have h := Nat.mul_le_mul_right d (Nat.pow_le_pow_left (by decide : 2≤3) k)
  omega

theorem roll_short_even_of (Arg0 : type_of% @roll_long_even) {u r : ℕ} (hr : FirstEven (9*u+2) r)
    (he : F r (9*u+2)%4=2) :
    (r=0 ∧ u%4=0) ∨ (r=1 ∧ u%8=7) ∨ (2≤r ∧ u%4=1) := by
  by_cases hh : 2≤r
  · exact Or.inr (Or.inr ⟨hh,(Arg0 hr hh).1⟩)
  interval_cases r
  · change (9*u+2)%4=2 at he
    exact Or.inl ⟨rfl,by omega⟩
  have ho : (9*u+2)%2=1 := hr.2 0 (by decide)
  change T (9*u+2)%4=2 at he
  unfold T at he
  split_ifs at he <;> omega

theorem roll_short_even {u r : ℕ} (hr : FirstEven (9*u+2) r)
    (he : F r (9*u+2)%4=2) :
    (r=0 ∧ u%4=0) ∨ (r=1 ∧ u%8=7) ∨ (2≤r ∧ u%4=1) :=
  roll_short_even_of roll_long_even hr he

theorem RollBase.one_class_of (Arg0 : type_of% @roll_one_return) (Arg1 : type_of% @RollBase.one_fork) (Arg2 : type_of% @roll_long_even) (Arg3 : type_of% @roll_short_even) {x u r : ℕ} (h : RollBase x (4*u+1)) (hx : LeastBad x)
    (hr : FirstEven (9*u+2) r) :
    F (r+2) (9*u+2)%3=2 ∧ 4*u+1<F (r+2) (9*u+2) ∧
    ((x=3*(4*u+1) ∧ 2≤r ∧ u%4=1 ∧ 64*F (r+2) (9*u+2)≥81*(4*u+1)+11) ∨
     (6*(4*u+1)+1<2*x ∧ 16*F (r+2) (9*u+2)≥27*(4*u+1)+5 ∧
       ((r=0 ∧ u%4=0) ∨ (r=1 ∧ u%8=7) ∨ (2≤r ∧ u%4=1)))) := by
  have hh := (Arg0 hr).2
  rcases ((Arg1 h) hx hr).2 with ⟨ha,he,hb⟩|⟨ha,he⟩
  · obtain ⟨_,h4,_⟩ := hh.resolve_right (by intro e;have := e.1;omega)
    obtain ⟨hc,hz,hm⟩ := Arg2 hr hb
    refine ⟨by omega,by omega,Or.inl ⟨ha,hb,hc,by omega⟩⟩
  obtain ⟨_,h4,_⟩ := hh.resolve_left (by intro e;have := e.1;omega)
  obtain ⟨d,hd⟩ := odd_power _ _ hr.2
  have hz := (Guard.climb hd).1
  have hl := Nat.mul_le_mul_right d (Nat.pow_le_pow_left (by decide : 2≤3) r)
  refine ⟨by omega,by omega,Or.inr ⟨by omega,by omega,Arg3 hr he⟩⟩

theorem RollBase.one_class {x u r : ℕ} (h : RollBase x (4*u+1)) (hx : LeastBad x)
    (hr : FirstEven (9*u+2) r) :
    F (r+2) (9*u+2)%3=2 ∧ 4*u+1<F (r+2) (9*u+2) ∧
    ((x=3*(4*u+1) ∧ 2≤r ∧ u%4=1 ∧ 64*F (r+2) (9*u+2)≥81*(4*u+1)+11) ∨
     (6*(4*u+1)+1<2*x ∧ 16*F (r+2) (9*u+2)≥27*(4*u+1)+5 ∧
       ((r=0 ∧ u%4=0) ∨ (r=1 ∧ u%8=7) ∨ (2≤r ∧ u%4=1)))) :=
  RollBase.one_class_of roll_one_return RollBase.one_fork roll_long_even roll_short_even h hx hr

theorem RollBase.one_residue_of (Arg0 : type_of% @RollBase.one_class) {x m : ℕ} (h : RollBase x m) (hx : LeastBad x) (hc : m%4=1) :
    (x=3*m ∧ m%16=5) ∨ (6*m+1<2*x ∧ (m%16=1 ∨ m%32=29 ∨ m%16=5)) := by
  obtain ⟨u,hu⟩ : ∃ u, m=4*u+1 := ⟨m/4,by omega⟩
  subst m
  obtain ⟨r,hr⟩ := first_even (9*u+2)
  obtain ⟨_,_,ha⟩ := (Arg0 h) hx hr
  omega

theorem RollBase.one_residue {x m : ℕ} (h : RollBase x m) (hx : LeastBad x) (hc : m%4=1) :
    (x=3*m ∧ m%16=5) ∨ (6*m+1<2*x ∧ (m%16=1 ∨ m%32=29 ∨ m%16=5)) :=
  RollBase.one_residue_of RollBase.one_class h hx hc

end
end Coverage.GcdAttack.Trio

