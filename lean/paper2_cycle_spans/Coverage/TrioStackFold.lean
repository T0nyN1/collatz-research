import Coverage.TrioStackRow
import Coverage.TrioRollAfter

namespace Coverage.GcdAttack.Trio
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark Coverage.Direct
noncomputable section

theorem stack_high (q u : ℕ) :
    F (2*q+1) (9*(2*4^q*u)+2)=3^(q+2)*u+1 := by
  have hn (a : ℕ) : F 1 (9*(2*a)+2)=9*a+1 := by
    change T (9*(2*a)+2)=9*a+1
    unfold T
    split_ifs <;> omega
  rw [addF (2*q) 1,show 2*4^q*u=4^q*(2*u) by ring,roll_scale_four,
    mul_left_comm (3^q) 2,hn,pow_add,show (3:ℕ)^2=9 by decide]
  ring

theorem StackRow.extend {j s p b c : ℕ} (h : StackRow j s p b c)
    {n u v : ℕ} (hv : 4*(2*4^(s+n)*u)+1=9^j*(4*v+1)) :
    F (2*(s+n)+1) v=3^(n+p)*u+1 := by
  have ht : 4*(2^(2*s+1)*(4^n*u))+1=9^j*(4*v+1) := by
    rw [stack_binary]
    rw [pow_add] at hv
    simpa only [mul_assoc] using hv
  rw [show 2*(s+n)+1=2*s+1+2*n by omega,addF (2*s+1) (2*n),h.lift ht,
    mul_left_comm (3^p) (4^n),alternating,pow_add,mul_assoc]

theorem StackRow.paid {j s p b c : ℕ} (h : StackRow j s p b c)
    {x w k d e n u : ℕ} (ht : RollTower x w k d)
    (hc : k=e+2*j) (hw : w=2*4^(s+n)*u) :
    ∃ a, 0<a ∧ a<x ∧ 4^j*(a+1)≤x ∧
      F (e+2+(2*(s+n)+1)) a=3^(n+p)*u+1 ∧
      F (2*(s+n)+1) (9*w+2)=3^(s+n+2)*u+1 := by
  have hp : 0<e ∨ 1<d := by
    by_contra! hh
    have hd := ht.odd
    have hh' := ht.top
    rw [hw,hc,show e=0 by omega,show d=1 by omega,zero_add,pow_mul,
      show (3:ℕ)^2=9 by decide] at hh'
    have hv : 4*(2*4^(s+n)*u)+1=9^j*(4*0+1) := hh'
    have hf := h.extend hv
    have h0 (i : ℕ) : F i 0=0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [addF i 1,ih]
        rfl
    rw [h0] at hf
    omega
  obtain ⟨v,a,_,ha,hg,hl,_,_,hv,hf⟩ := ht.level hc hp
  rw [hw] at hv
  refine ⟨a,ha,hg,hl,?_,by rw [hw];exact stack_high _ _⟩
  rw [addF (e+2) (2*(s+n)+1),hf]
  exact h.extend hv

end
end Coverage.GcdAttack.Trio

