import Coverage.ShadeSplitRoot
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

def unjoined (n : ℕ) :=
  ¬∃ i j, orbit T i (3*n+1)=orbit T j (3*n+2)

theorem comes_along (n i : ℕ) : comes n=comes (orbit T i n) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [orbit_succ',←comes_step (orbit T i n),ih]

theorem split_unjoined (n : ℕ) (h : splitAt n) : unjoined n := by
  rintro ⟨i,j,he⟩
  exact h ((comes_along _ i).trans ((congrArg comes he).trans (comes_along _ j).symm))

theorem shade_meet_root_of (S : type_of% @shade_split_root) :
    AllReachOne ↔ LightSet unjoined := by
  constructor
  · intro h
    apply light_none
    intro n
    obtain ⟨i,he⟩ := short_of_all h (show 0<3*n+1 by omega)
    obtain ⟨j,hf⟩ := short_of_all h (show 0<3*n+2 by omega)
    exact fun hn => hn ⟨i,j,he.trans hf.symm⟩
  exact fun h => S.mpr (light_subset split_unjoined h)

theorem shade_meet_root : AllReachOne ↔ LightSet unjoined :=
  shade_meet_root_of shade_split_root

end
end Coverage.Shade
