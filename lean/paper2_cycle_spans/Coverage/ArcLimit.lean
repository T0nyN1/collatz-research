import Coverage.ArcSeparation
import Coverage.ArcSixth
import Coverage.AffineBound
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Shade

theorem arc_barrier {p q k C n m D : ℕ} (h : FarSlope k C)
    (hp : 0 < q) (hl : m ≤ q) (hm : C*D < m^n)
    (hd : 0 < Sep.delta p q) (hu : (q:ℝ)^n * Sep.delta p q ≤ D) :
    k < q := by
  by_contra! he
  have hv := h p q hp he
  rw [abs_of_pos hd] at hv
  have hw : (C:ℝ)*D < (q:ℝ)^n := by exact_mod_cast (hm.trans_le (Nat.pow_le_pow_left hl n))
  have hc := mul_lt_mul_of_pos_right hw hd
  have ht := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) D)
  linarith only [hc,ht,hu]

theorem arc_limit_of (A : type_of% @affine_bound) (B : type_of% @arc_separation)
    (L : type_of% @arc_log) (S : type_of% @arc_sixth)
    {p q : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : ArcData p q y a)
    (ha : a 0=1) :
    10^27 < q ∧ 0 < Sep.delta p q ∧ (q:ℝ)^5 * Sep.delta p q ≤ 320 := by
  have hq := b.size
  have hp : 0 < q := by omega
  obtain ⟨hl,h4,_⟩ := L b d ha
  have h4' : (q:ℝ)^3 * Sep.delta p q ≤ ((80:ℕ):ℝ) := by simpa using h4
  have ha' := arc_barrier (show FarSlope 8191 32000 from A 8191) hp hq
    (by decide : 32000*80 < 306^3) hl h4'
  have hb := arc_barrier B.1 hp (show 8192 ≤ q by omega)
    (by decide : 200000000*80 < 8192^3) hl h4'
  have h6 := S b d ha hb.le
  have h6' : (q:ℝ)^5 * Sep.delta p q ≤ ((320:ℕ):ℝ) := by simpa using h6
  exact ⟨arc_barrier B.2 hp hb.le (by decide : (2*10^28)*320 < (2^25)^5) hl h6',hl,h6⟩

theorem arc_limit {p q : ℕ} {y a : ℕ → ℤ} (b : ArcBand p q) (d : ArcData p q y a)
    (ha : a 0=1) :
    10^27 < q ∧ 0 < Sep.delta p q ∧ (q:ℝ)^5 * Sep.delta p q ≤ 320 :=
  arc_limit_of affine_bound arc_separation arc_log arc_sixth b d ha
end
end Coverage.Direct
