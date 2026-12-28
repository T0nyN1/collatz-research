import Coverage.TorchJoin
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem torch_step_of (J : type_of% @torch_join)
    {D : ℕ} (r : TorchReady D) : TorchReady (D+4) := by
  obtain ⟨j,b,k,h⟩ := r
  have l := J j 11 b
  have u := J j 11 (9*b-2)
  rw [h.low,show torchRun 11 1=1 by decide,show torchWt 11 1=11 by decide] at l
  rw [h.high,show torchRun 11 17=17 by decide,show torchWt 11 17=7 by decide] at u
  refine ⟨j+11,b,k+1,?_,h.shift,?_,l.1,u.1,?_,?_⟩
  · have := h.ticks;omega
  · exact lt_of_lt_of_le h.fits (Nat.pow_le_pow_right (by decide) (by omega))
  · have := h.loWt;omega
  have := h.hiWt;omega

theorem torch_step {D : ℕ} (r : TorchReady D) : TorchReady (D+4) :=
  torch_step_of torch_join r

end
end Coverage.Direct
