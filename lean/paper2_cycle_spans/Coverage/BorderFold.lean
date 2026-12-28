import Coverage.BorderRebase
import Coverage.TorchFork
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem border_fold_of (M : type_of% @flank_move) (R : type_of% @border_rebase) (B : type_of% @first_fork) (T₀ : type_of% @flow_order_even)
    {x a t r : ℕ}
    (ha : 0<a) (hb : (a+1)%12=0) (h : Flank x (a+1) a t)
    (hr : FirstEven a r) (he : F r a%4=0) :
    0<t ∧ Flank x (a/2+1) (a/2) (t-1) := by
  have ho : a%2=1 := by omega
  have hh := (B (by omega : 1<a) ho hr).2.resolve_right (by intro h;have := h.1;omega)
  have hu : F 1 (a+1)=a/2+1 := by change T _=_;unfold T;split <;> omega
  have hd : 2<F 1 a := by change 2<T _;unfold T;split <;> omega
  obtain ⟨ht,hk⟩ := M h hu (rfl : F 1 a=F 1 a) (by omega) hd
  have hq : F (r+1) (F 1 a)=F (r+2) a := by
    rw [←addF,show 1+(r+1)=r+2 by omega]
  exact ⟨ht,R hk (hq.trans hh.2.symm) (by rw [hq];exact T₀ (by omega) hr)⟩

theorem border_fold {x a t r : ℕ}
    (ha : 0<a) (hb : (a+1)%12=0) (h : Flank x (a+1) a t)
    (hr : FirstEven a r) (he : F r a%4=0) :
    0<t ∧ Flank x (a/2+1) (a/2) (t-1) :=
  border_fold_of flank_move border_rebase first_fork flow_order_even ha hb h hr he

end
end Coverage.Direct
