import Coverage.SidBack
import Coverage.ArcLog
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section
open Finset Real

theorem sid_weight {p q k r : ℕ} {y a : ℕ → ℤ} {η : ℝ} (b : ArcBand p q)
    (d : SidData p q k y a) (e : ArcRoot q η) (hr : r < q) :
    η^p*(η^(arcJump p q r) * (y (arcJump p q r):ℝ)) =
      3*(η^r*(y r:ℝ))+η^r*(a r:ℝ) := by
  have hl := b.low
  have hu := b.high
  obtain ⟨h,_,hd⟩ := arc_jump_div (by omega : q < p) (by omega) hr
  have he := d.rule _ hr
  rw [hd] at he
  have hm := congrArg (fun z : ℤ => (z:ℝ)) he
  push_cast at hm
  rw [←mul_assoc,←pow_add,h,pow_add,pow_mul,e.eq,mul_assoc,hm]
  ring

theorem sid_peak {p q k : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : SidData p q k y a)
    :
    ∃ X : ℝ, 3*Sep.delta p q*X ≤ 4*q ∧ ∀ i < q, 0 < y i ∧ (y i:ℝ) ≤ X := by
  have := b.size
  have hq : 0 < q := by omega
  obtain ⟨η,e⟩ := arc_root_ex hq
  obtain ⟨r,hr,hmax⟩ := exists_max_image (range q) (fun s => η^s*(y s:ℝ))
    (nonempty_range_iff.mpr hq.ne')
  have hr' := mem_range.mp hr
  have hpos (i) (hi : i < q) : 0 < (y i:ℝ) := by exact_mod_cast d.pos _ hi
  have hη : 0 < η := zero_lt_one.trans e.one
  let X := η^r*(y r:ℝ)
  have hx : 0 < X := mul_pos (pow_pos hη _) (hpos _ hr')
  refine ⟨X,?_,?_⟩
  · obtain ⟨hs,hj,_⟩ := sid_prev b hr'
    have he := sid_weight b d e hs
    rw [hj] at he
    have hmh := hmax _ (mem_range.mpr hs)
    have hv : η^(sidPrev p q r)*(a (sidPrev p q r):ℝ) ≤ 2*2 :=
      mul_le_mul (arc_root_range e hs.le).2
        (by exact_mod_cast (d.low _ hs).2)
        (by have := (d.low _ hs).1;positivity) (by norm_num)
    have hh : (η^p-3)*X ≤ 4 := by unfold X;linarith only [he,hmh,hv]
    have hm := Real.log_le_sub_one_of_pos (by positivity : 0 < η^p/3)
    rw [arc_log_base e]
    have hq' : (0:ℝ) < q := by positivity
    linarith only [mul_le_mul_of_nonneg_right hm (mul_pos hq' hx).le,
      mul_le_mul_of_nonneg_left hh hq'.le]
  intro i hi
  refine ⟨d.pos _ hi,le_trans ?_ (hmax _ (mem_range.mpr hi))⟩
  exact le_mul_of_one_le_left (hpos _ hi).le (arc_root_range e hi.le).1
end
end Coverage.Direct
