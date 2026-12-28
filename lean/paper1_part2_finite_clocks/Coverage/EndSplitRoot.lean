import Coverage.EndEqual
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

def HarmSet (P : ℕ → Prop) : Prop := Light 1 (flag P)
theorem harm_none {P : ℕ → Prop} (h : ∀ n, ¬P n) : HarmSet P := by
  unfold HarmSet Light charge
  simp [flag,h]

theorem harm_subset {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) (hq : HarmSet Q) :
    HarmSet P := by
  unfold HarmSet at *
  apply hq.cut
  intro n
  by_cases hp : P n
  · simp [flag,hp,h n hp]
  · simp [flag,hp]

theorem end_split_root_of (E : type_of% @end_equal) :
    BackDensity → (AllReachOne ↔ HarmSet splitAt) := by
  intro D
  constructor
  · intro h
    apply harm_none
    intro n
    have ha : comes (3*n+1) := short_of_all h (by omega)
    have hb : comes (3*n+2) := short_of_all h (by omega)
    simp [splitAt,ha,hb]
  intro h n hn
  have hd : Light 1 (defect (flag comes)) := by
    unfold HarmSet at h
    exact h.cut (fun j => (flag_diff j).symm.le)
  have he := (E D comes_kept).mp hd n hn
  have h1 : comes 1 := ⟨0,rfl⟩
  have hc : comes n := by
    by_contra h0
    simp [flag,h0,h1] at he
  obtain ⟨k,hk⟩ := hc
  exact ordinary_of_short k hk

theorem end_split_root (D : BackDensity) : AllReachOne ↔ HarmSet splitAt :=
  end_split_root_of end_equal D

end
end Coverage.Shade
