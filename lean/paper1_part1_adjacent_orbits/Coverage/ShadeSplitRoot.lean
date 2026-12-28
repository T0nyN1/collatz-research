import Coverage.ShadeEqual
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

open scoped Classical

def flag (P : ℕ → Prop) (n : ℕ) : ℝ := if P n then 1 else 0
def splitAt (n : ℕ) := comes (3*n+1)≠comes (3*n+2)
def LightSet (P : ℕ → Prop) := Light high (flag P)

theorem comes_kept : Preserved (flag comes) := by
  intro n
  simp only [flag,comes_step n]

theorem flag_diff (n : ℕ) :
    |flag splitAt n|=|defect (flag comes) n| := by
  by_cases h : comes (3*n+1) <;> by_cases e : comes (3*n+2) <;>
    norm_num [flag,defect,row,splitAt,h,e]

theorem light_none {P : ℕ → Prop} (h : ∀ n, ¬P n) : LightSet P := by
  unfold LightSet Light charge
  simp [flag,h]

theorem light_subset {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) (hq : LightSet Q) :
    LightSet P := by
  unfold LightSet at *
  apply hq.cut
  intro n
  by_cases hp : P n
  · simp [flag,hp,h n hp]
  · simp [flag,hp]

theorem shade_split_root_of (E : type_of% @shade_equal) :
    AllReachOne ↔ LightSet splitAt := by
  constructor
  · intro h
    apply light_none
    intro n
    have ha : comes (3*n+1) := short_of_all h (by omega)
    have hb : comes (3*n+2) := short_of_all h (by omega)
    simp [splitAt,ha,hb]
  intro h n hn
  have hd : Light high (defect (flag comes)) := by
    unfold LightSet at h
    exact h.cut (fun j => (flag_diff j).symm.le)
  have he := (E comes_kept).mp hd n hn
  have h1 : comes 1 := ⟨0,rfl⟩
  have hc : comes n := by
    by_contra h0
    simp [flag,h0,h1] at he
  obtain ⟨k,hk⟩ := hc
  exact ordinary_of_short k hk

theorem shade_split_root : AllReachOne ↔ LightSet splitAt :=
  shade_split_root_of shade_equal

end
end Coverage.Shade
