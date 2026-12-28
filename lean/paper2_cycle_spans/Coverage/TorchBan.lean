import Coverage.TorchLink
import Coverage.TorchFork
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem torch_ban_of (A : type_of% @torch_link) (B : type_of% @torch_fork) (M : type_of% @meter_halt)
    {x v g L : ℕ} (p : Meter x v g L) {D u z r : ℕ}
    (h : TorchReady D) (hv : v+1=8^D*u) (hu : 0<u)
    (hs : 9^(D+1)*u=2*z+7) (hr : FirstEven z r) : F r z%4=0 := by
  have hz : 9≤z := by
    obtain ⟨j,b,k,e⟩ := h
    have := e.ticks
    have hp : 81≤9^(D+1)*u :=
      le_trans (Nat.pow_le_pow_right (by decide : 0<9) (by omega : 2≤D+1))
        (Nat.le_mul_of_pos_right _ hu)
    omega
  by_contra hf
  have he : F r z%4=2 := by have := hr.1;omega
  obtain ⟨ha,hb⟩ := B hz hr he
  obtain ⟨w,n,hn,hw⟩ := A h hv hu hs.symm (by omega : 6*z+4+17=3*(9^(D+1)*u)) ha hb
  exact M p hn hw

theorem torch_ban {x v g L : ℕ} (p : Meter x v g L) {D u z r : ℕ}
    (h : TorchReady D) (hv : v+1=8^D*u) (hu : 0<u)
    (hs : 9^(D+1)*u=2*z+7) (hr : FirstEven z r) : F r z%4=0 :=
  torch_ban_of torch_link torch_fork meter_halt p h hv hu hs hr

end
end Coverage.Direct
