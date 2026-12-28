import Coverage.TintFlat
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

variable {α : Type} {f : ℕ → α} {N : ℕ}

theorem tint_base_of (D : type_of% @tint_digits) (F : type_of% @tint_flat) :
    ∀ {α : Type} {f : ℕ → α} {N : ℕ}, Steady f → Twins f N → 0<N →
      ∀ x, x<18*N → x%3≠0 → f x=row f N := by
  intro α f N hf ht hN
  have hall := F (D hf ht) hN
  have aux (b : ℕ) : ∀ x, 3*N≤x+b → x<18*N → x%3≠0 → f x=row f N := by
    induction b with
    | zero =>
      intro x hl hu hx
      have h1 : f (3*(x/3)+1)=row f N := hall (x/3) (by omega) (by omega)
      rcases show x%3=1 ∨ x%3=2 by omega with h|h
      · rw [show 3*(x/3)+1=x by omega] at h1
        exact h1
      · rw [ht (x/3) (by omega) (by omega), show 3*(x/3)+2=x by omega] at h1
        exact h1
    | succ b ih =>
      intro x hl hu hx
      by_cases ha : 3*N≤x+b
      · exact ih x ha hu hx
      exact (hf.1 x (by omega)).symm.trans (ih (2*x) (by omega) (by omega) (by omega))
  intro x hu hx
  exact aux (3*N) x (by omega) hu hx

theorem tint_base (hf : Steady f) (ht : Twins f N) (hN : 0<N) :
    ∀ x, x<18*N → x%3≠0 → f x=row f N :=
  tint_base_of tint_digits tint_flat hf ht hN

end
end Coverage.Shade
