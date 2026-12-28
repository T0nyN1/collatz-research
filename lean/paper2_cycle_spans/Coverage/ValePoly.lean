import Coverage.ValeMon
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.Sep Nat

theorem vale_poly {d i j : ℕ} (h : i+2*j+1 ≤ d) :
    ∃ P : ℝ → ℝ, (∀ u, HasDerivAt P (u^i*(u^2-1225)^j) u) ∧
      ∀ t : ℤ, Cleared (lcmUpto d) (P t) := by
  induction j generalizing i with
  | zero =>
    have hp : (0:ℝ) < ((i+1:ℕ):ℝ) := by positivity
    refine ⟨fun u => u^(i+1)/((i+1:ℕ):ℝ),?_,?_⟩
    · intro u
      convert (hasDerivAt_pow (i+1) u).div_const ((i+1:ℕ):ℝ) using 1
      rw [pow_zero,mul_one,Nat.add_sub_cancel,mul_div_cancel_left₀ _ hp.ne']
    intro t
    obtain ⟨k,hk⟩ := divides_shift (by omega : i+1 ≤ d) (Nat.zero_le d) (by omega)
    rw [Nat.cast_zero,sub_zero] at hk
    refine ⟨k*t^(i+1),?_⟩
    rw [hk,Int.cast_mul,Int.cast_pow,mul_assoc,mul_div_cancel₀ _ hp.ne']
  | succ j ih =>
    obtain ⟨P,hP,hp⟩ := ih (i:=i+2) (by omega)
    obtain ⟨Q,hQ,hq⟩ := ih (i:=i) (by omega)
    refine ⟨fun u => P u-1225*Q u,?_,?_⟩
    · intro u
      convert (hP u).sub ((hQ u).const_mul 1225) using 1
      ring
    intro t
    exact (hp t).sub (by simpa using (hq t).smul 1225)
end
end Coverage.Direct
