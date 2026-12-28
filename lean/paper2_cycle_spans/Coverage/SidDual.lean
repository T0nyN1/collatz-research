import Coverage.SidMass
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
open Finset

def sidFour (q i j m n : ℕ) (f : ℕ → ℤ) (r : ℕ) : ℤ :=
  arcShift q i f r + arcShift q j f r - (arcShift q m f r + arcShift q n f r)

theorem sid_dual_of (C : type_of% @sid_column) (M : type_of% @arc_mass)
    {p q k i j m n : ℕ} {y a : ℕ → ℤ} {η : ℝ} (b : ArcBand p q) (d : SidData p q k y a)
    (e : ArcRoot q η) (hk : k ≤ q) (hi : i<k) (hj : j<k) (hm : m<k) (hn : n<k)
    (ho : 0 < η^i+η^j-(η^m+η^n)) :
    arcMass q η (sidFour q i j m n y) = (η^i+η^j-(η^m+η^n))*arcMass q η y ∧
    ∀ r < q, 0 < sidFour q i j m n y r := by
  have he : arcMass q η (sidFour q i j m n y) =
      (η^i+η^j-(η^m+η^n))*arcMass q η y := by
    calc
      _ = arcMass q η (arcShift q i y) + arcMass q η (arcShift q j y) -
          (arcMass q η (arcShift q m y) + arcMass q η (arcShift q n y)) := by
        unfold arcMass sidFour
        simp only [Int.cast_sub,Int.cast_add,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
      _ = _ := by
        rw [M e (hi.le.trans hk),M e (hj.le.trans hk),M e (hm.le.trans hk),M e (hn.le.trans hk)]
        ring
  have hrule : ArcRule p q (sidFour q i j m n y) (sidFour q i j m n a) := by
    intro s hs
    simp only [sidFour,mul_sub,mul_add,(C b d hk hi).rule s hs,(C b d hk hj).rule s hs,
      (C b d hk hm).rule s hs,(C b d hk hn).rule s hs]
    ring
  have hl (s) (hs : s < q) :
      -2 ≤ sidFour q i j m n a s ∧ sidFour q i j m n a s ≤ 2 := by
    have h₁ := (C b d hk hi).bit _ hs
    have h₂ := (C b d hk hj).bit _ hs
    have h₃ := (C b d hk hm).bit _ hs
    have h₄ := (C b d hk hn).bit _ hs
    unfold sidFour
    omega
  refine ⟨he,?_⟩
  have := b.size
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hp : 0 < arcMass q η (sidFour q i j m n y) := he.symm ▸
    mul_pos ho (hq.trans_le (arc_mass_pos e d.pos))
  have h₁ : ∃ r < q, 0 < sidFour q i j m n y r := by
    by_contra! h
    exact hp.not_ge (sum_nonpos fun s hs =>
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (zero_lt_one.trans e.one).le _)
        (Int.cast_nonpos.mpr (h s (mem_range.mp hs))))
  obtain ⟨r,hr,hh⟩ := h₁
  exact fun s hs => sid_sign b hrule hl hr hs hh

theorem sid_dual {p q k i j m n : ℕ} {y a : ℕ → ℤ} {η : ℝ}
    (b : ArcBand p q) (d : SidData p q k y a)
    (e : ArcRoot q η) (hk : k ≤ q) (hi : i<k) (hj : j<k) (hm : m<k) (hn : n<k)
    (ho : 0 < η^i+η^j-(η^m+η^n)) :
    arcMass q η (sidFour q i j m n y) = (η^i+η^j-(η^m+η^n))*arcMass q η y ∧
    ∀ r < q, 0 < sidFour q i j m n y r :=
  sid_dual_of sid_column arc_mass b d e hk hi hj hm hn ho
end
end Coverage.Direct
