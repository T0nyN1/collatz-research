import Coverage.ArcCorner
import Coverage.ArcScale
import Coverage.ArcBalance
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Finset

set_option maxHeartbeats 1000000 in
theorem arc_mass4 (M : type_of% @arc_mass) {q : ℕ} {η : ℝ}
    (e : ArcRoot q η) (hq : 16 ≤ q) (y : ℕ → ℤ) :
    arcMass q η (arcFour q y) = arcFactor4 η * arcMass q η y := by
  calc
    _ = arcMass q η (arcShift q 0 y) - arcMass q η (arcShift q 1 y) - arcMass q η (arcShift q 2 y) + arcMass q η (arcShift q 4 y) + arcMass q η (arcShift q 7 y) - arcMass q η (arcShift q 9 y) - arcMass q η (arcShift q 10 y) + arcMass q η (arcShift q 11 y) := by
      unfold arcMass arcFour
      simp only [←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl
      intro r _
      push_cast
      ring
    _ = _ := by
      rw [M e (by omega : 0 ≤ q),
        M e (by omega : 1 ≤ q),
        M e (by omega : 2 ≤ q),
        M e (by omega : 4 ≤ q),
        M e (by omega : 7 ≤ q),
        M e (by omega : 9 ≤ q),
        M e (by omega : 10 ≤ q),
        M e (by omega : 11 ≤ q)]
      unfold arcFactor4
      ring

set_option maxHeartbeats 1000000 in
theorem arc_mass6 (M : type_of% @arc_mass) {q : ℕ} {η : ℝ}
    (e : ArcRoot q η) (hq : 16 ≤ q) (y : ℕ → ℤ) :
    arcMass q η (arcSix q y) = arcFactor6 η * arcMass q η y := by
  calc
    _ = arcMass q η (arcShift q 0 y) - 2*arcMass q η (arcShift q 1 y) + arcMass q η (arcShift q 3 y) + arcMass q η (arcShift q 5 y) - 2*arcMass q η (arcShift q 8 y) + arcMass q η (arcShift q 11 y) + arcMass q η (arcShift q 13 y) - 2*arcMass q η (arcShift q 15 y) + arcMass q η (arcShift q 16 y) := by
      unfold arcMass arcSix
      simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl
      intro r _
      push_cast
      ring
    _ = _ := by
      rw [M e (by omega : 0 ≤ q),
        M e (by omega : 1 ≤ q),
        M e (by omega : 3 ≤ q),
        M e (by omega : 5 ≤ q),
        M e (by omega : 8 ≤ q),
        M e (by omega : 11 ≤ q),
        M e (by omega : 13 ≤ q),
        M e (by omega : 15 ≤ q),
        M e (by omega : 16 ≤ q)]
      unfold arcFactor6
      ring

theorem arc_combine {q k : ℕ} {η C f : ℝ} {u y : ℕ → ℤ}
    (e : ArcRoot q η) (hq : 0 < q) (hy : ∀ r < q, 0 < y r)
    (hu : (∀ r < q, 0 < u r) ∨ (∀ r < q, u r < 0))
    (hp : 0 < f ∧ (q:ℝ)^k * f ≤ C) (he : arcMass q η u = f * arcMass q η y) :
    (q:ℝ)^(k+1) ≤ C * arcMass q η y := by
  have hq' : (0:ℝ) < q := by positivity
  have hy' := hq'.trans_le (arc_mass_pos e hy)
  have hm : (q:ℝ) ≤ arcMass q η u := by
    rcases hu with h|h
    · exact arc_mass_pos e h
    have hc := arc_mass_neg e h
    rw [he] at hc
    exact (hc.not_gt (mul_pos hp.1 hy')).elim
  calc
    _ = (q:ℝ)^k * q := by rw [pow_succ]
    _ ≤ (q:ℝ)^k * arcMass q η u := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = ((q:ℝ)^k*f) * arcMass q η y := by rw [he,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hp.2 hy'.le

theorem arc_lower_of (M : type_of% @arc_mass) (S : type_of% @arc_scale)
    (C : type_of% @arc_corner) (E : type_of% @arc_error) (T0 : type_of% @arc_trich)
    {p q : ℕ} {η : ℝ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : ArcData p q y a)
    (e : ArcRoot q η) (ha : a 0=1) :
    (q:ℝ)^5 ≤ 60*arcMass q η y ∧
    ((q:ℝ)^7 ≤ 240*arcMass q η y ∨ ArcSmall p q 6 (arcSix q y)) := by
  have := b.size
  have hq : 16 ≤ q := by omega
  have hq' : 0 < q := by omega
  refine ⟨arc_combine e hq' d.pos (C b d ha) (S e hq).1 (arc_mass4 M e hq y),?_⟩
  have sig := (E b d).2
  by_cases hs : ArcSmall p q 6 (arcSix q y)
  · exact Or.inr hs
  have hσ := T0 b sig (by decide)
  exact Or.inl (arc_combine e hq' d.pos (hσ.imp_right (fun h => h.resolve_right hs))
    (S e hq).2 (arc_mass6 M e hq y))

theorem arc_lower {p q : ℕ} {η : ℝ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : ArcData p q y a)
    (e : ArcRoot q η) (ha : a 0=1) :
    (q:ℝ)^5 ≤ 60*arcMass q η y ∧
    ((q:ℝ)^7 ≤ 240*arcMass q η y ∨ ArcSmall p q 6 (arcSix q y)) :=
  arc_lower_of arc_mass arc_scale arc_corner arc_error arc_trich b d e ha
end
end Coverage.Direct
