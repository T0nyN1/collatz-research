import Coverage.HarmPrefix
import Coverage.EndSplitRoot
-- T307 (public copy): import block pruned; removed: Coverage.HarmMeetRoot
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

def ratio (P : ℕ → Prop) (k : ℕ) := (hits P k:ℝ)/(2:ℝ)^k

theorem ratio_nn (P : ℕ → Prop) (k : ℕ) : 0≤ratio P k := by
  unfold ratio
  positivity

theorem harm_count_of (H : type_of% @harm_prefix) :
    ∀ P : ℕ → Prop, HarmSet P ↔ Summable (ratio P) := by
  intro P
  have he : massAt (flag P)=ratio P := by
    funext k
    simp only [massAt,ratio,hits_eq,abs_of_nonneg (flag_nn P _)]
  rw [HarmSet,H,he]

theorem harm_count (P : ℕ → Prop) : HarmSet P ↔ Summable (ratio P) :=
  harm_count_of harm_prefix P

end
end Coverage.Shade
