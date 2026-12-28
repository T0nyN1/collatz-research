import Coverage.ArcLower
import Coverage.LogForm
import Coverage.MarkFare
-- T289 (audit copy): import block pruned; removed: 
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Real

theorem arc_log_base {p q : ℕ} {η : ℝ} (e : ArcRoot q η) :
    Sep.delta p q = q * Real.log (η^p/3) := by
  have hη : 0 < η := lt_trans zero_lt_one e.one
  have hm : Real.log 2 = q*Real.log η := by rw [←log_pow,e.eq]
  rw [Sep.delta,hm,log_div (by positivity) (by norm_num),log_pow]
  ring

theorem arc_product (B : type_of% @arc_balance) {p q : ℕ} {η : ℝ} {y a : ℕ → ℤ}
    (b : ArcBand p q) (d : ArcData p q y a) (e : ArcRoot q η) :
    0 < Sep.delta p q ∧ 3*Sep.delta p q * arcMass q η y ≤ 4*(q:ℝ)^2 := by
  have := b.size
  have hq : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hm := hq.trans_le (arc_mass_pos e d.pos)
  obtain ⟨he,hl,hu⟩ := B b d e
  have hη : 3 < η^p := by
    apply lt_of_sub_pos
    exact pos_of_mul_pos_left (he.symm ▸ hq.trans_le hl : 0 < (η^p-3)*arcMass q η y) hm.le
  rw [arc_log_base e]
  refine ⟨mul_pos hq (Real.log_pos (by linarith only [hη])),?_⟩
  have hh := Real.log_le_sub_one_of_pos (by linarith only [hη] : 0 < η^p/3)
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hq.le) hm.le
  linarith only [hs,mul_le_mul_of_nonneg_left (he.le.trans hu) hq.le]

theorem arc_log_bound {q n : ℕ} {C S D : ℝ} (hq : 0 < q)
    (hh : 0 < D ∧ 3*D*S ≤ 4*(q:ℝ)^2) (hC : 0 ≤ C)
    (hs : (q:ℝ)^(n+2) ≤ C*S) :
    (q:ℝ)^n*D ≤ 4*C/3 := by
  have h := mul_le_mul_of_nonneg_right hs hh.1.le
  rw [pow_add] at h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (q:ℝ)^2)
  linarith only [h,mul_le_mul_of_nonneg_left hh.2 hC]

theorem arc_log_of (B : type_of% @arc_balance) (L : type_of% @arc_lower)
    {p q : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : ArcData p q y a)
    (ha : a 0=1) :
    0 < Sep.delta p q ∧ (q:ℝ)^3 * Sep.delta p q ≤ 80 ∧
    ((q:ℝ)^5 * Sep.delta p q ≤ 320 ∨ ArcSmall p q 6 (arcSix q y)) := by
  have := b.size
  have hq : 0 < q := by omega
  obtain ⟨η,e⟩ := arc_root_ex hq
  have hh := arc_product B b d e
  obtain ⟨h4,h6⟩ := L b d e ha
  refine ⟨hh.1,?_,h6.imp_left (fun h => ?_)⟩
  · exact (arc_log_bound (n:=3) hq hh (by norm_num : (0:ℝ) ≤ 60) h4).trans (by norm_num)
  · exact (arc_log_bound (n:=5) hq hh (by norm_num : (0:ℝ) ≤ 240) h).trans (by norm_num)

theorem arc_log {p q : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : ArcData p q y a)
    (ha : a 0=1) :
    0 < Sep.delta p q ∧ (q:ℝ)^3 * Sep.delta p q ≤ 80 ∧
    ((q:ℝ)^5 * Sep.delta p q ≤ 320 ∨ ArcSmall p q 6 (arcSix q y)) :=
  arc_log_of arc_balance arc_lower b d ha
end
end Coverage.Direct
