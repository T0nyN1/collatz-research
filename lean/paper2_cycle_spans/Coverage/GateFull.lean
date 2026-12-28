import Coverage.GateArms
import Coverage.TrioPeakExit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem gate_full_of (L : type_of% @gate_lift) (A : type_of% @gate_arms)
    (G : type_of% @peak_gate) (P : type_of% @neg_five_pair)
    {x z u m : ℕ} (hx : 3*z<8*x+25) (h : z+5=8^(m+1)*u)
    (hc : u%8=5) :
    ∃ a i j, 0<a ∧ a<x ∧ 3*m+6 < i ∧ F i z=F j a ∧
      ((a=3*(8^m*u)-5 ∧ j+3=i) ∨
       (a=2^(2*m+1)*u-1 ∧ j+(m+2)=i) ∨
       (a=2*(8^m*u)-5 ∧ j+2=i)) := by
  obtain ⟨v,hv,he⟩ := L h hc
  obtain ⟨h₂,hl,h₁,ha,hb⟩ := A hx h hv (by omega)
  by_cases hf : (9*v+5)%4=0
  · have hg : 9^(m+1)*u=32*((9*v+5)/4)+5 := by rw [pow_succ',mul_assoc,hv];omega
    obtain ⟨a,ha',he',h₃,h₄⟩ := P h hg
    rw [pow_succ',mul_assoc] at h
    exact ⟨a,3*(m+1)+5,3*(m+1)+3,ha',by omega,by omega,h₄.trans h₃.symm,
      Or.inr (Or.inr ⟨by omega,by omega⟩)⟩
  obtain ⟨s,hs,hm⟩ := G (by omega : 1<9*v+5) hf
  rcases hm with hm|hm
  · refine ⟨2^(2*m+1)*u-1,3*m+6+s,2*m+4+s,h₂,by omega,by omega,?_,
      Or.inr (Or.inl ⟨rfl,by omega⟩)⟩
    rw [addF (3*m+6) s,addF (2*m+4) s,he,hb]
    exact hm
  refine ⟨3*(8^m*u)-5,3*m+6+s,3*m+3+s,by omega,h₁,by omega,?_,
    Or.inl ⟨rfl,by omega⟩⟩
  rw [addF (3*m+6) s,addF (3*m+3) s,he,ha]
  exact hm

theorem gate_full {x z u m : ℕ} (hx : 3*z<8*x+25) (h : z+5=8^(m+1)*u)
    (hc : u%8=5) :
    ∃ a i j, 0<a ∧ a<x ∧ 3*m+6 < i ∧ F i z=F j a ∧
      ((a=3*(8^m*u)-5 ∧ j+3=i) ∨
       (a=2^(2*m+1)*u-1 ∧ j+(m+2)=i) ∨
       (a=2*(8^m*u)-5 ∧ j+2=i)) :=
  gate_full_of gate_lift gate_arms peak_gate neg_five_pair hx h hc
end
end Coverage.Direct
