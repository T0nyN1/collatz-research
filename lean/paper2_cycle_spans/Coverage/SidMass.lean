import Coverage.SidPeak
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
open Finset

theorem sid_fac_eq {p q k : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q)
    (d : SidData p q k y a) {r : ℕ} (hr : r<q) :
    2*arcShift q (p-q) y r = 3*y r+a r := by
  rw [←d.rule _ hr]
  have := b.low
  unfold arcFac arcJump arcShift arcAt arcSc
  split_ifs <;> try omega
  all_goals
    simp only [show r-(p-q)=q+r-p by omega,show q+r-(p-q)=2*q+r-p by omega]
    ring

theorem sid_mass_of (M : type_of% @arc_mass)
    {p q k : ℕ} {η : ℝ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : SidData p q k y a)
    (e : ArcRoot q η) :
    3*Sep.delta p q*arcMass q η y ≤ q*arcMass q η a := by
  have lo := b.low
  have hi := b.high
  have hj : p-q ≤ q := by omega
  have hb : (η^p-3)*arcMass q η y = arcMass q η a := by
    have hm : 2*arcMass q η (arcShift q (p-q) y) = 3*arcMass q η y+arcMass q η a := by
      unfold arcMass
      rw [mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro r hr
      have hc := congrArg (fun n : ℤ => (n:ℝ)) (sid_fac_eq b d (mem_range.mp hr))
      push_cast at hc
      linear_combination η^r * hc
    have hη : 2*η^(p-q)=η^p := by rw [←e.eq,←pow_add,show q+(p-q)=p by omega]
    rw [M e hj,←mul_assoc,hη] at hm
    linarith only [hm]
  have hη : 0 < η := zero_lt_one.trans e.one
  have hx := Real.log_le_sub_one_of_pos (by positivity : 0 < η^p/3)
  have hy := (Nat.cast_nonneg q).trans (arc_mass_pos e d.pos)
  rw [arc_log_base e,←hb]
  linarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg (Nat.cast_nonneg q) hy)]

theorem sid_mass {p q k : ℕ} {η : ℝ} {y a : ℕ → ℤ} (b : ArcBand p q)
    (d : SidData p q k y a) (e : ArcRoot q η) :
    3*Sep.delta p q*arcMass q η y ≤ q*arcMass q η a :=
  sid_mass_of arc_mass b d e
end
end Coverage.Direct
