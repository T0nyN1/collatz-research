import Coverage.SidRootData
import Coverage.SidCube
import Coverage.SidSquare
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
theorem sid_window_of (R : type_of% @sid_root_data) (C : type_of% @sid_cube)
    (S : type_of% @sid_square)
    {x p q k : ℕ} (l : ArcLoop x p q) (h : 0 < k) (hk : k ≤ q) (ht : SidSpan x p q k) :
    (k:ℝ)^3*Sep.delta p q < 576*q ∧ (3 ≤ k → 4*q*Sep.delta p q < 1) := by
  obtain ⟨b,hl,hu,y,a,d⟩ := R l h ht
  refine ⟨?_,S b d hk⟩
  by_cases he : 3 ≤ k
  · exact C b d hk hl he
  have hm : (k:ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg k) hm 3) hl.le
  linarith only [h₁,hu,hl]

theorem sid_window {x p q k : ℕ} (l : ArcLoop x p q) (h : 0 < k)
    (hk : k ≤ q) (ht : SidSpan x p q k) :
    (k:ℝ)^3*Sep.delta p q < 576*q ∧ (3 ≤ k → 4*q*Sep.delta p q < 1) :=
  sid_window_of sid_root_data sid_cube sid_square l h hk ht
end
end Coverage.Direct
