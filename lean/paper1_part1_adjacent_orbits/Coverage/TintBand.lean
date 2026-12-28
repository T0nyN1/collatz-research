import Coverage.TintBase
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

variable {α : Type} {f : ℕ → α} {N : ℕ}

theorem tint_band_of (B : type_of% @tint_base) :
    ∀ {α : Type} {f : ℕ → α} {N : ℕ}, Steady f → Twins f N → 0<N →
      ∀ x, 0<x → x≤12*N → f x=f 1 := by
  intro α f N hf ht hN
  have hup := B hf ht hN
  intro x hx hu
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases Nat.mod_two_eq_zero_or_one x with h|h
    · have he := hf.1 (x/2) (by omega)
      rw [show 2*(x/2)=x by omega] at he
      exact he.trans (ih _ (by omega) (by omega) (by omega))
    have he := hf.2 (x/2)
    rw [show 2*(x/2)+1=x by omega] at he
    apply Eq.trans _ (hup 1 (by omega) (by decide)).symm
    rcases he with he|he <;> exact he.trans (hup _ (by omega) (by omega))

theorem tint_band (hf : Steady f) (ht : Twins f N) (hN : 0<N) :
    ∀ x, 0<x → x≤12*N → f x=f 1 := tint_band_of tint_base hf ht hN

end
end Coverage.Shade
