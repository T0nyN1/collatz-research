import Coverage.SidDual
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
open Finset

theorem sid_pair_of (M : type_of% @sid_mass) (D : type_of% @sid_dual)
    {p q k i j m n : ℕ} {y a : ℕ → ℤ} {η : ℝ}
    (b : ArcBand p q) (d : SidData p q k y a) (e : ArcRoot q η)
    (hk : k ≤ q) (hi : i<k) (hj : j<k) (hm : m<k) (hn : n<k)
    (ho : 0 < η^i+η^j-(η^m+η^n)) :
    3*Sep.delta p q ≤ 2*q*(η^i+η^j-(η^m+η^n)) := by
  obtain ⟨he,hp⟩ := D b d e hk hi hj hm hn ho
  have hl : arcMass q η a ≤ 2*arcMass q η (sidFour q i j m n y) := by
    unfold arcMass
    rw [mul_sum]
    apply sum_le_sum
    intro s hs
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_lt_one.trans e.one).le _)
    have hh := mem_range.mp hs
    exact_mod_cast (show a s ≤ 2*sidFour q i j m n y s by have := d.low _ hh; have := hp _ hh;omega)
  have := b.size
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  rw [he] at hl
  apply le_of_mul_le_mul_right _ (hq.trans_le (arc_mass_pos e d.pos))
  linarith only [M b d e,mul_le_mul_of_nonneg_left hl hq.le]

theorem sid_pair {p q k i j m n : ℕ} {y a : ℕ → ℤ} {η : ℝ}
    (b : ArcBand p q) (d : SidData p q k y a) (e : ArcRoot q η)
    (hk : k ≤ q) (hi : i<k) (hj : j<k) (hm : m<k) (hn : n<k)
    (ho : 0 < η^i+η^j-(η^m+η^n)) :
    3*Sep.delta p q ≤ 2*q*(η^i+η^j-(η^m+η^n)) :=
  sid_pair_of sid_mass sid_dual b d e hk hi hj hm hn ho
end
end Coverage.Direct
