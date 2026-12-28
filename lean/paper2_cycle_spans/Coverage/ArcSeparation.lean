import Coverage.ArcBrackets
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Shade Real

theorem arc_det {Q M C k : ℕ} (h : Q.Coprime M) (hk : k < Q) (hc : 0 < C)
    (ht : 100*(Q+k) ≤ 69*C) (he : C*|Sep.delta M Q| ≤ 1) : FarSlope k C := by
  intro u v hv hvk
  by_contra! hu
  have hw := det_separate h hv (hvk.trans_lt hk) u
  have h₁ := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) C)
  have h₂ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) v)
  have h₃ := mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg (α:=ℝ) Q)
  have h₄ : (100:ℝ)*(Q+v) ≤ 69*C := by exact_mod_cast (show 100*(Q+v) ≤ 69*C by omega)
  have h₅ := mul_lt_mul_of_pos_left log_two_gt_d9 (by positivity : (0:ℝ) < C)
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem arc_separation_of (A : type_of% @arc_brackets) :
    FarSlope (2^25) 200000000 ∧ FarSlope (10^27) (2*10^28) := by
  obtain ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩ := A
  norm_num [Sep.delta] at ha hb hc hd
  constructor
  · apply arc_det (Q:=53715833) (M:=85137581) (by decide)
      (by decide) (by decide) (by decide)
    rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) 200000000),←abs_mul,abs_le]
    norm_num [Sep.delta]
    constructor <;> linarith only [ha,hb,hc,hd]
  apply arc_det (Q:=11322003431549588082278945047) (M:=17944950872042346761961472173)
    (by decide) (by decide) (by decide) (by decide)
  rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (2*10^28)),←abs_mul,abs_le]
  norm_num [Sep.delta]
  constructor <;> linarith only [ha,hb,hc,hd]

theorem arc_separation :
    FarSlope (2^25) 200000000 ∧ FarSlope (10^27) (2*10^28) :=
  arc_separation_of arc_brackets
end
end Coverage.Direct
