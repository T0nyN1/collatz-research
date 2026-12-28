import Coverage.ArcShift
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Finset Real

structure ArcRoot (q : ℕ) (η : ℝ) : Prop where
  one : 1 < η
  eq : η^q = 2

theorem arc_root_ex {q : ℕ} (hq : 0 < q) : ∃ η, ArcRoot q η := by
  refine ⟨Real.exp (Real.log 2/q),Real.one_lt_exp_iff.mpr
    (div_pos (Real.log_pos (by norm_num)) (by positivity)),?_⟩
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0),
    Real.exp_log (by norm_num)]

theorem arc_root_range {q n : ℕ} {η : ℝ} (e : ArcRoot q η) (hn : n ≤ q) :
    1 ≤ η^n ∧ η^n ≤ 2 :=
  ⟨one_le_pow₀ e.one.le,(pow_le_pow_right₀ e.one.le hn).trans e.eq.le⟩

def arcMass (q : ℕ) (η : ℝ) (f : ℕ → ℤ) : ℝ := ∑ r ∈ range q, η^r*(f r:ℝ)

theorem arc_term {q j r : ℕ} {η : ℝ} (e : ArcRoot q η) (hj : j ≤ q) (f : ℕ → ℤ) :
    η^r * (arcShift q j f r:ℝ) = η^j * (η^(arcAt q j r) * (f (arcAt q j r):ℝ)) := by
  unfold arcShift
  rw [Int.cast_mul,←mul_assoc,←mul_assoc,←pow_add]
  by_cases h : j ≤ r
  · simp [arcAt,arcSc,h,show j+(r-j)=r by omega]
  simp [arcAt,arcSc,h,show j+(q+r-j)=q+r by omega,pow_add,e.eq]
  left;ring

theorem arc_mass {q j : ℕ} {η : ℝ} (e : ArcRoot q η) (hj : j ≤ q) (f : ℕ → ℤ) :
    arcMass q η (arcShift q j f) = η^j * arcMass q η f := by
  unfold arcMass
  rw [mul_sum]
  apply sum_bij (fun r _ => arcAt q j r)
  · exact fun r hr => mem_range.mpr (arc_at_lt hj (mem_range.mp hr))
  · intro r hr s hs h
    simp only [mem_range] at hr hs
    unfold arcAt at h
    split_ifs at h <;> omega
  · intro s hs
    have h := arc_at_lt (Nat.sub_le q j) (mem_range.mp hs)
    refine ⟨_,mem_range.mpr h,?_⟩
    rw [mem_range] at hs
    unfold arcAt
    split_ifs <;> omega
  exact fun r _ => arc_term e hj f
end
end Coverage.Direct
