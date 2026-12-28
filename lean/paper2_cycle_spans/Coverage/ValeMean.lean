import Coverage.ValeSign
import Coverage.ValeChoose
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.Sep

theorem vale_mean_of (P : type_of% @vale_primed) (S : type_of% @vale_sign)
    (n : ℕ) :
    ∃ (F : ℝ → ℝ) (D : ℝ), 0 ≤ D ∧ D ≤ 3650*16206^n ∧
      (∀ z, ValeEnd z → Cleared (valeL n) (F z-D*Real.log z)) ∧
      0 < F 1-F (4/3) ∧ F 1-F (4/3) ≤ 25/120^n ∧
      0 < F (3/2)-F (4/3) ∧ F (3/2)-F (4/3) ≤ 25/120^n := by
  obtain ⟨F,D,h0,hD,hF,hE⟩ := P n
  refine ⟨F,D,h0,hD,hE,?_⟩
  have hv (a b : ℝ) (ha : 0 < a) (hab : a < b) :=
    exists_hasDerivAt_eq_slope F (fun z => valeForm n z/z) hab
      (fun x hx => (hF _ (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hF _ (ha.trans hx.1))
  obtain ⟨x,⟨hx,hx'⟩,he⟩ := hv 1 (4/3) (by norm_num) (by norm_num)
  obtain ⟨y,⟨hy,hy'⟩,hf⟩ := hv (4/3) (3/2) (by norm_num) (by norm_num)
  have ha := S n hx (by linarith : x < 3/2)
  have hb := S n (by linarith : 1 < y) hy'
  have h1 := ha.2.1 hx'
  have h2 := hb.2.2 hy
  have h3 := (abs_le.mp ha.1).1
  have h4 := (abs_le.mp hb.1).2
  have h5 : (0:ℝ) < 1/120^n := by positivity
  rw [eq_div_iff (by norm_num)] at he hf
  have ht (v : ℝ) : v/120^n=v*(1/120^n) := by ring
  rw [ht 49] at h3 h4
  rw [ht 25]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [he,hf,h1,h2,h3,h4,h5]

theorem vale_mean (n : ℕ) :
    ∃ (F : ℝ → ℝ) (D : ℝ), 0 ≤ D ∧ D ≤ 3650*16206^n ∧
      (∀ z, ValeEnd z → Cleared (valeL n) (F z-D*Real.log z)) ∧
      0 < F 1-F (4/3) ∧ F 1-F (4/3) ≤ 25/120^n ∧
      0 < F (3/2)-F (4/3) ∧ F (3/2)-F (4/3) ≤ 25/120^n :=
  vale_mean_of vale_primed vale_sign n
end
end Coverage.Direct
