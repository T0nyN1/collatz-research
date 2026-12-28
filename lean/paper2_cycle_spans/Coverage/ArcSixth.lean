import Coverage.ArcRigid
import Coverage.ArcLog
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem arc_sixth_of (L : type_of% @arc_log) (P : type_of% @arc_peak)
    (R : type_of% @arc_rigid)
    {p q : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : ArcData p q y a)
    (ha : a 0=1) (hq : 2^25 ≤ q) :
    (q:ℝ)^5 * Sep.delta p q ≤ 320 := by
  rcases (L b d ha).2.2 with h|h
  · exact h
  have := b.size
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨η,e⟩ := arc_root_ex (show 0 < q by omega)
  obtain ⟨X,hx,hp⟩ := P b d e ha
  have hu := R b d e (X:=X) (by linarith only [hx,pow_nonneg hq'.le 4]) hp h
  have hl : (2:ℝ)^25 ≤ q := by exact_mod_cast hq
  have he : (60:ℝ)*96*400^6 < (q:ℝ)^3 :=
    lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hl 3)
  linarith only [hx,hu,mul_lt_mul_of_pos_right he hq']

theorem arc_sixth {p q : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : ArcData p q y a)
    (ha : a 0=1) (hq : 2^25 ≤ q) :
    (q:ℝ)^5 * Sep.delta p q ≤ 320 :=
  arc_sixth_of arc_log arc_peak arc_rigid b d ha hq
end
end Coverage.Direct
