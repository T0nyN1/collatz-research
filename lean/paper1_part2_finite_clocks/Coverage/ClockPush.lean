import Coverage.ClockFlip
import Coverage.ApClock
-- T307 (public copy): imports added (no longer provided through a pruned import chain)
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

theorem clock_push (d x : ℕ) : ∃ a b, (a=d ∨ a=3*d) ∧
    ∀ p k n, late a b p k n → late (2*d) x p k n := by
  have hz : ∃ a, (a=d ∨ a=3*d) ∧ ∀ i, T (2*d*i+x)=a*i+T x := by
    by_cases h : x%2=0
    · refine ⟨d,.inl rfl,fun i => ?_⟩
      rw [mul_assoc]
      unfold T
      split_ifs <;> omega
    refine ⟨3*d,.inr rfl,fun i => ?_⟩
    rw [mul_assoc,mul_assoc]
    unfold T
    split_ifs <;> omega
  obtain ⟨a,ha,hg⟩ := hz
  refine ⟨a,T x,ha,?_⟩
  rintro p k n h ⟨i,hi,j,hj,he⟩
  apply h
  refine ⟨i,hi,j,hj,?_⟩
  rw [←hg,←hg,←orbit_succ,←orbit_succ,orbit_succ',orbit_succ',he]

end
end Coverage.Shade
