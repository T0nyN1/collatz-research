import Coverage.TrioRollClass

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

/-- One active high value together with all prices in the original budget. -/
structure RollTower (x w k d : ℕ) : Prop where
  active : RollHit x (9*w+2)
  width : 2≤k
  odd : d%2=1
  unit : d%3≠0
  top : 4*w+1=3^k*d
  price : 2^k*d≤x

theorem roll_even_factor {u r : ℕ} (hr : FirstEven (9*u+2) r) :
    ∃ d, 3*u+1=2^r*d ∧ F r (9*u+2)+1=3^(r+1)*d ∧ d%2=1 ∧ d%3≠0 := by
  have hg : 2^r ∣ 3*(3*u+1) := by
    rw [show 3*(3*u+1)=9*u+2+1 by omega]
    exact odd_power _ _ hr.2
  obtain ⟨d,hd⟩ := ((by decide : Nat.Coprime 2 3).pow_left r).dvd_of_dvd_mul_left hg
  have ha : 9*u+2+1=2^r*(3*d) := by rw [mul_left_comm,←hd];omega
  have hz := (Guard.climb ha).1
  rw [mul_left_comm,←mul_assoc,←pow_succ'] at hz
  refine ⟨d,hd,hz,?_,?_⟩
  · by_contra! h
    obtain ⟨b,hb⟩ : ∃ b, d=2*b := ⟨d/2,by omega⟩
    rw [hb,mul_left_comm] at hz
    have := hr.1
    omega
  intro h
  obtain ⟨b,hb⟩ : ∃ b, d=3*b := ⟨d/3,by omega⟩
  rw [hb,mul_left_comm] at hd
  omega

theorem RollBase.one_tower_of (Arg0 : type_of% @roll_even_factor) (Arg1 : type_of% @roll_one_return) (Arg2 : type_of% @RollBase.one_fork) {x u r : ℕ} (h : RollBase x (4*u+1)) (hx : LeastBad x)
    (hr : FirstEven (9*u+2) r) :
    ∃ k d, 3*u+1=2^r*d ∧ RollTower x (F (r+2) (9*u+2)) k d ∧
      ((x=3*(4*u+1) ∧ k=r+1) ∨ (3*(4*u+1)<x ∧ k=r+2)) := by
  obtain ⟨d,hd,hz,ho,hu⟩ := Arg0 hr
  obtain ⟨hf,hh⟩ := Arg1 hr
  have hn := h.hit.trans (show RollHit (9*(4*u+1)+2) (9*F (r+2) (9*u+2)+2)
    from ⟨r+4,0,hf⟩)
  rcases ((Arg2 h) hx hr).2 with ⟨ha,he,hb⟩|⟨ha,he⟩
  · obtain ⟨_,h4,_⟩ := hh.resolve_right (by intro e;have := e.1;omega)
    refine ⟨r+1,d,hd,⟨hn,by omega,ho,hu,by omega,?_⟩,Or.inl ⟨ha,rfl⟩⟩
    rw [pow_succ',mul_assoc,←hd]
    omega
  obtain ⟨_,h4,_⟩ := hh.resolve_left (by intro e;have := e.1;omega)
  refine ⟨r+2,d,hd,⟨hn,by omega,ho,hu,?_,?_⟩,Or.inr ⟨ha,rfl⟩⟩
  · rw [pow_succ' 3 (r+1),mul_assoc,←hz]
    omega
  rw [show r+2=r+1+1 from rfl,pow_succ',mul_assoc,pow_succ',mul_assoc,←hd]
  omega

theorem RollBase.one_tower {x u r : ℕ} (h : RollBase x (4*u+1)) (hx : LeastBad x)
    (hr : FirstEven (9*u+2) r) :
    ∃ k d, 3*u+1=2^r*d ∧ RollTower x (F (r+2) (9*u+2)) k d ∧
      ((x=3*(4*u+1) ∧ k=r+1) ∨ (3*(4*u+1)<x ∧ k=r+2)) :=
  RollBase.one_tower_of roll_even_factor roll_one_return RollBase.one_fork h hx hr

theorem RollTower.residue {x w k d : ℕ} (h : RollTower x w k d) : w%9=2 := by
  obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le h.width
  have hh := h.top
  rw [hq,pow_add,mul_assoc,show (3:ℕ)^2=9 by decide] at hh
  omega

theorem RollTower.level {x w k d q j : ℕ} (h : RollTower x w k d) (he : k=q+2*j)
    (hp : 0<q ∨ 1<d) :
    ∃ v a, 0<v ∧ 0<a ∧ a<x ∧ 4^j*(a+1)≤x ∧ a+1=2^q*d ∧
      4*v+1=3^q*d ∧ 4*w+1=9^j*(4*v+1) ∧ F (q+2) a=v := by
  have hm : 4*w+1=9^j*(3^q*d) := by
    rw [h.top,he,pow_add,pow_mul,show (3:ℕ)^2=9 by decide,mul_left_comm,←mul_assoc]
  have hg : 4^j*(2^q*d)≤x := by
    have hl := h.price
    rw [he,pow_add,pow_mul,show (2:ℕ)^2=4 by decide,mul_assoc,mul_left_comm] at hl
    exact hl
  have hr : 9^j%4=1 := by rw [Nat.pow_mod];norm_num
  have hf : (3^q*d)%4=1 := by
    have hh : (4*w+1)%4=1 := by omega
    rw [hm,Nat.mul_mod,hr,one_mul,Nat.mod_mod] at hh
    exact hh
  have hd : 1<2^q*d := by
    rcases hp with hq|hd
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hq
      rw [pow_add,pow_one,mul_assoc]
      have hd := h.odd
      have hp : 0<d := by omega
      have := show 0<2^b*d from by positivity
      omega
    have := Nat.mul_le_mul_right d (show 0<2^q by positivity)
    omega
  have hl := Nat.mul_le_mul_right d (Nat.pow_le_pow_left (by decide : 2≤3) q)
  have hx := Nat.mul_le_mul_right (2^q*d) (show 0<4^j by positivity)
  let v := (3^q*d)/4
  let a := 2^q*d-1
  have hv : 4*v+1=3^q*d := by unfold v;omega
  have ha : a+1=2^q*d := by unfold a;omega
  refine ⟨v,a,by omega,by omega,by omega,by rw [ha];exact hg,ha,hv,by rw [hv];exact hm,?_⟩
  have ht := (Guard.climb ha).1
  rw [addF q 2,show F q a=4*v by omega]
  change T (T (4*v))=v
  unfold T
  split_ifs <;> omega

end
end Coverage.GcdAttack.Trio

