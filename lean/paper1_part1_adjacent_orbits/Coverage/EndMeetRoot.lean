import Coverage.EndSplitRoot
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem end_meet_root_of (S : type_of% @end_split_root) :
    BackDensity → (AllReachOne ↔ HarmSet unjoined) := by
  intro D
  constructor
  · intro h
    apply harm_none
    intro n
    obtain ⟨i,he⟩ := short_of_all h (show 0<3*n+1 by omega)
    obtain ⟨j,hf⟩ := short_of_all h (show 0<3*n+2 by omega)
    exact fun hn => hn ⟨i,j,he.trans hf.symm⟩
  exact fun h => (S D).mpr (harm_subset split_unjoined h)

theorem end_meet_root (D : BackDensity) : AllReachOne ↔ HarmSet unjoined :=
  end_meet_root_of end_split_root D

end
end Coverage.Shade
