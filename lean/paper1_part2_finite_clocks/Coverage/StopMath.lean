import Coverage.StopPair
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

def moveAt (j a b : ℕ) := if a=j ∧ b≠j then 1 else 0

theorem stop_math (h : symmetricMove a b e) (j : ℕ) :
    b+e=2*a ∧ b^3+e^3≤2*a^3+6*a ∧ (b-j)+(e-j)=2*(a-j)+moveAt j a b := by
  refine ⟨by unfold symmetricMove at h;omega,?_,?_⟩
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring_nf <;> omega
  unfold moveAt
  unfold symmetricMove at h
  split <;> omega

end
end Coverage.Shade
