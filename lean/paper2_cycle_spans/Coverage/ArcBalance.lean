import Coverage.ArcMass
import Coverage.ArcError
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Finset

theorem arc_mass_pos {q : ℕ} {η : ℝ} {f : ℕ → ℤ} (e : ArcRoot q η)
    (hp : ∀ r < q, 0 < f r) : (q:ℝ) ≤ arcMass q η f := by
  calc
    _ = ∑ _r ∈ range q, (1:ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro r hr
      have h := mem_range.mp hr
      exact one_le_mul_of_one_le_of_one_le (arc_root_range e h.le).1
        (by exact_mod_cast (show (1:ℤ) ≤ f r from hp _ h))

theorem arc_mass_neg {q : ℕ} {η : ℝ} {f : ℕ → ℤ} (e : ArcRoot q η)
    (hn : ∀ r < q, f r < 0) : arcMass q η f ≤ 0 := by
  apply sum_nonpos
  intro r hr
  exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith [e.one]) _)
    (Int.cast_nonpos.mpr (hn _ (mem_range.mp hr)).le)

theorem arc_fac_eq {p q : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q)
    (d : ArcData p q y a) {r : ℕ} (hr : r<q) :
    2*arcShift q (p-q) y r = 3*y r+a r := by
  rw [←d.rule _ hr]
  have := b.low
  unfold arcFac arcJump arcShift arcAt arcSc
  split_ifs <;> try omega
  all_goals
    simp only [show r-(p-q)=q+r-p by omega,show q+r-(p-q)=2*q+r-p by omega]
    ring

theorem arc_balance_of (M : type_of% @arc_mass)
    {p q : ℕ} {η : ℝ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : ArcData p q y a)
    (e : ArcRoot q η) :
    (η^p-3)*arcMass q η y = arcMass q η a ∧
    (q:ℝ) ≤ arcMass q η a ∧ arcMass q η a ≤ 4*q := by
  have lo := b.low
  have hi := b.high
  have hj : p-q ≤ q := by omega
  refine ⟨?_,arc_mass_pos e (fun r hr => (d.low r hr).1),?_⟩
  · have hm : 2*arcMass q η (arcShift q (p-q) y) = 3*arcMass q η y+arcMass q η a := by
      unfold arcMass
      rw [mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro r hr
      have hc := congrArg (fun n : ℤ => (n:ℝ)) (arc_fac_eq b d (mem_range.mp hr))
      push_cast at hc
      linear_combination η^r * hc
    have hη : 2*η^(p-q)=η^p := by rw [←e.eq,←pow_add,show q+(p-q)=p by omega]
    rw [M e hj,←mul_assoc,hη] at hm
    linarith only [hm]
  calc
    _ ≤ ∑ _r ∈ range q, (4:ℝ) := by
      apply sum_le_sum
      intro r hr
      have h := mem_range.mp hr
      have hw := arc_root_range e h.le
      have ha : (a r:ℝ) ≤ 2 := by exact_mod_cast (d.low _ h).2
      exact (mul_le_mul_of_nonneg_left ha (by linarith [hw.1])).trans (by linarith [hw.2])
    _ = _ := by simp [mul_comm]

theorem arc_balance {p q : ℕ} {η : ℝ} {y a : ℕ → ℤ} (b : ArcBand p q)
    (d : ArcData p q y a) (e : ArcRoot q η) :
    (η^p-3)*arcMass q η y = arcMass q η a ∧
    (q:ℝ) ≤ arcMass q η a ∧ arcMass q η a ≤ 4*q :=
  arc_balance_of arc_mass b d e
end
end Coverage.Direct
