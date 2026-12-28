import Coverage.ClockFlip
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

def momentIneq (a b c : ℕ) :=
  2*a≤b+c ∧ b^3+c^3≤2*a^3+4*a+b+c

theorem cubic_shift (a b c : ℕ)
    (h : (b=a ∧ c=a) ∨ (a=0 ∧ b=1 ∧ c=1) ∨
      (b+1=a ∧ c=a+1) ∨ (c+1=a ∧ b=a+1)) : momentIneq a b c := by
  unfold momentIneq
  refine ⟨by omega,?_⟩
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    ring_nf <;> omega

theorem clock_balance {a b c u v w : ℕ} (h : b+c=1) (g : v+w=1) :
    momentIneq (Pay.width a u) (Pay.width (a+b) (u+v)) (Pay.width (a+c) (u+w)) := by
  apply cubic_shift
  unfold Pay.width
  omega

end
end Coverage.Shade
