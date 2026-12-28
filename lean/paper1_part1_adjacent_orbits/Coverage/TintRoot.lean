import Coverage.TintBand
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

def comes (n : ℕ) : Prop := ∃ t, orbit T t n=1
def TwinIntervals := ∀ M : ℕ, ∃ N≥M, Twins comes N

theorem comes_step (x : ℕ) : comes x=comes (T x) := by
  apply propext
  constructor
  · rintro ⟨_|t,h⟩
    · change x=1 at h
      subst x
      exact ⟨1,by decide⟩
    exact ⟨t,h⟩
  rintro ⟨t,h⟩
  exact ⟨t+1,h⟩

theorem comes_steady : Steady comes := by
  constructor
  · intro n _
    rw [comes_step (2*n),show T (2*n)=n by unfold T;split <;> omega]
  · intro n
    right
    rw [comes_step (2*n+1),show T (2*n+1)=3*n+2 by unfold T;split <;> omega]

theorem tint_root_of (B : type_of% @tint_band) : AllReachOne ↔ TwinIntervals := by
  constructor
  · intro h M
    refine ⟨M,le_rfl,?_⟩
    intro j _ _
    apply propext
    exact ⟨fun _ => short_of_all h (by omega),fun _ => short_of_all h (by omega)⟩
  intro h x hx
  obtain ⟨N,hN,ht⟩ := h x
  have hc : comes x := (B comes_steady ht (by omega) x hx (by omega)).symm ▸
    (show comes 1 from ⟨0,rfl⟩)
  obtain ⟨t,he⟩ := hc
  exact ordinary_of_short t he

theorem tint_root : AllReachOne ↔ TwinIntervals := tint_root_of tint_band

end
end Coverage.Shade
