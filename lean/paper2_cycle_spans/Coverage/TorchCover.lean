import Coverage.TorchStep
import Coverage.TorchSeeds
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem torch_cover_of (S : type_of% @torch_step) (B : type_of% @torch_seeds)
    {D : ℕ} (h : 35≤D) : TorchReady D := by
  have aux {a : ℕ} (r : TorchReady a) (n : ℕ) : TorchReady (a+4*n) := by
    induction n with
    | zero => simpa
    | succ n ih => rw [Nat.mul_succ,←add_assoc];exact S ih
  rcases B with ⟨b₀,b₃,b₁,b₂⟩
  rcases show D%4=0 ∨ D%4=1 ∨ D%4=2 ∨ D%4=3 by omega with h₀|h₁|h₂|h₃
  · convert aux b₀ ((D-8)/4) using 1;omega
  · convert aux b₁ ((D-25)/4) using 1;omega
  · convert aux b₂ ((D-38)/4) using 1;omega
  convert aux b₃ ((D-11)/4) using 1;omega

theorem torch_cover {D : ℕ} (h : 35≤D) : TorchReady D :=
  torch_cover_of torch_step torch_seeds h

end
end Coverage.Direct
