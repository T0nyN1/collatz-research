import Collatz.Basic.Defs
import FirstMerge.Goal
import InverseOpt
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Topology.Algebra.InfiniteSum.Real
-- T307 (public copy): import block pruned; removed: Coverage.ApMeet
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}
variable {m i j : ℕ}

def late (d x p c n : ℕ) :=
  ¬∃ i ∈ range (c+1), ∃ j ∈ range (c+1),
    orbit T i (d*n+x)=orbit T j (d*(n+p)+x)

theorem late_mono {c v n : ℕ} (h : c≤v) (hv : late d x p v n) : late d x p c n := by
  rintro ⟨i,hi,j,hj,he⟩
  simp only [mem_range] at hi hj
  exact hv ⟨i,mem_range.mpr (by omega),j,mem_range.mpr (by omega),he⟩

theorem ap_clock (h : AllReachOne) (d x p N : ℕ) :
    ∃ c, ∀ n<N, 0<d*n+x → ¬late d x p c n := by
  induction N with
  | zero => exact ⟨0,fun n hn => by omega⟩
  | succ N ih =>
    obtain ⟨c,hc⟩ := ih
    by_cases hd : 0<d*N+x
    · obtain ⟨i,hi⟩ := short_of_all h hd
      obtain ⟨j,hj⟩ := short_of_all h (show 0<d*(N+p)+x by rw [Nat.mul_add];omega)
      refine ⟨c+i+j,?_⟩
      intro n hn hp he
      by_cases h' : n=N
      · subst n
        exact he ⟨i,mem_range.mpr (by omega),j,mem_range.mpr (by omega),hi.trans hj.symm⟩
      exact hc n (by omega) hp (late_mono (by omega) he)
    refine ⟨c,?_⟩
    intro n hn hp
    have hne : n≠N := by rintro rfl;omega
    exact hc n (by omega) hp

end
end Coverage.Shade
