import Coverage.TorchPair
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem torch_fork_of (S : type_of% @stack_fork) (E : type_of% @flow_order_even)
    {z r : ℕ} (hz : 9≤z) (hr : FirstEven z r) (he : F r z%4=2) :
    F (1+(r+2)) (2*z)=F (1+(r+2)) (6*z+4) ∧ 2<F (1+(r+2)) (2*z) := by
  have ha : F 1 (2*z)=z := by change T _=_;unfold T;split <;> omega
  have hb : F 1 (6*z+4)=3*z+2 := by change T _=_;unfold T;split <;> omega
  rw [addF 1,addF 1,ha,hb]
  exact ⟨((S hr).resolve_left (by intro h;have := h.1;omega)).2.symm,E hz hr⟩

theorem torch_fork {z r : ℕ} (hz : 9≤z) (hr : FirstEven z r) (he : F r z%4=2) :
    F (1+(r+2)) (2*z)=F (1+(r+2)) (6*z+4) ∧ 2<F (1+(r+2)) (2*z) :=
  torch_fork_of stack_fork flow_order_even hz hr he

end
end Coverage.Direct
