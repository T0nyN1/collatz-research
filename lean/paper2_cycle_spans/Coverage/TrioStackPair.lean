import Coverage.TrioStackFold

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem stack_odd_tail {u : ℕ} (hu : u%2=1) (q : ℕ) :
    F 1 (3^(q+1)*u+1)=F 1 (3^q*u) := by
  have ho : 3^q*u%2=1 := by rw [Nat.mul_mod,hu,Nat.pow_mod];norm_num
  rw [pow_succ',mul_assoc]
  change T (3*(3^q*u)+1)=T (3^q*u)
  unfold T
  split_ifs <;> omega

theorem stack_even_tail (u q : ℕ) :
    F 1 (3^q*(2*u)+1)=3^(q+1)*u+2 := by
  rw [mul_left_comm,pow_succ',mul_assoc]
  change T (2*(3^q*u)+1)=3*(3^q*u)+2
  unfold T
  split_ifs <;> omega

theorem RollTower.high_odd {x w k d q u : ℕ} (ht : RollTower x w k d)
    (hw : w=2*4^q*u) (hu : u%2=1) : RollHit x (3^(q+1)*u) := by
  refine ht.active.trans ⟨2*q+1+1,1,?_⟩
  rw [hw,addF (2*q+1) 1,stack_high]
  exact stack_odd_tail hu (q+1)

theorem StackRow.odd_pair {j s p b c : ℕ} (h : StackRow j s p b c)
    {x w k d n u l : ℕ} (ht : RollTower x w k d)
    (hc : 2*j≤k) (hw : w=2*4^(s+n)*u) (hu : u%2=1) (hl : n+p=l+1) :
    RollHit x (3^(s+n+1)*u) ∧
      ∃ a, 0<a ∧ a<x ∧ 4^j*(a+1)≤x ∧
        F (k-2*j+2+(2*(s+n)+1)+1) a=F 1 (3^l*u) := by
  obtain ⟨a,ha,hg,hb,hf,_⟩ := h.paid ht (show k=k-2*j+2*j by omega) hw
  refine ⟨ht.high_odd hw hu,a,ha,hg,hb,?_⟩
  rw [addF (k-2*j+2+(2*(s+n)+1)) 1,hf,hl]
  exact stack_odd_tail hu l

theorem StackRow.even_pair {j s p b c : ℕ} (h : StackRow j s p b c)
    {x w k d n u : ℕ} (ht : RollTower x w k d)
    (hc : 2*j≤k) (hw : w=2*4^(s+n)*(2*u)) :
    RollHit x (3^(s+n+3)*u+2) ∧
      ∃ a, 0<a ∧ a<x ∧ 4^j*(a+1)≤x ∧
        F (k-2*j+2+(2*(s+n)+1)+1) a=3^(n+p+1)*u+2 := by
  obtain ⟨a,ha,hg,hb,hf,hh⟩ := h.paid ht (show k=k-2*j+2*j by omega) hw
  refine ⟨ht.active.trans ⟨2*(s+n)+1+1,0,?_⟩,a,ha,hg,hb,?_⟩
  · rw [addF (2*(s+n)+1) 1,hh,stack_even_tail]
    rfl
  rw [addF (k-2*j+2+(2*(s+n)+1)) 1,hf,stack_even_tail]

theorem StackRow.odd_exclude {j s p b c : ℕ} (h : StackRow j s p b c)
    {x w k d n u l : ℕ} (ht : RollTower x w k d) (hx : LeastBad x)
    (hc : 2*j≤k) (hw : w=2*4^(s+n)*u) (hu : u%2=1) (hl : n+p=l+1) :
    ¬RollHit (3^(s+n+1)*u) (3^l*u) := by
  intro hh
  obtain ⟨hh₁,a,_,hg,_,hf⟩ := h.odd_pair ht hc hw hu hl
  have hh₂ : RollHit (3^l*u) a := ⟨1,_,hf.symm⟩
  exact hg.not_ge (hx.2 a (((hh₁.trans hh).trans hh₂).bad hx.1))

theorem StackRow.even_exclude {j s p b c : ℕ} (h : StackRow j s p b c)
    {x w k d n u : ℕ} (ht : RollTower x w k d) (hx : LeastBad x)
    (hc : 2*j≤k) (hw : w=2*4^(s+n)*(2*u)) :
    ¬RollHit (3^(s+n+3)*u+2) (3^(n+p+1)*u+2) := by
  intro hh
  obtain ⟨hh₁,a,_,hg,_,hf⟩ := h.even_pair ht hc hw
  have hh₂ : RollHit (3^(n+p+1)*u+2) a := ⟨0,_,hf.symm⟩
  exact hg.not_ge (hx.2 a (((hh₁.trans hh).trans hh₂).bad hx.1))

end
end Coverage.GcdAttack.Trio

