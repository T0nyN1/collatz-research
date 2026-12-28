import Coverage.ShadeCorrect
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Archimedean.Basic
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

def depth2 (j : ℕ) := Nat.log 2 (3^j)
def tone (j : ℕ) := (3:ℝ)^j/2^depth2 j

theorem tone_compare {i j k l : ℕ} (h : 3^i*2^k=3^j*2^l) : i≤j := by
  apply (Nat.pow_dvd_pow_iff_le_right (show 1<3 by decide)).mp
  apply ((show Nat.Coprime 3 2 by decide).pow i l).dvd_of_dvd_mul_right
  rw [←h]
  exact dvd_mul_right _ _

theorem shade_powers :
    (∀ j, 1≤tone j ∧ tone j<2) ∧ Function.Injective tone := by
  constructor
  · intro j
    unfold tone depth2
    rw [le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity),one_mul,←pow_succ']
    exact ⟨by exact_mod_cast Nat.pow_log_le_self 2 (show 3^j≠0 by positivity),
      by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) (3^j)⟩
  intro i j h
  unfold tone at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have he : 3^i*2^depth2 j=3^j*2^depth2 i := by exact_mod_cast h
  exact Nat.le_antisymm (tone_compare he) (tone_compare he.symm)

end
end Coverage.Shade
