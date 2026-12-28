import Coverage.ArcLimit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.Sep Nat

def ValeEnd (z : ℝ) := z=1 ∨ z=4/3 ∨ z=3/2

def ValePrim (d : ℕ) (f : ℝ → ℝ) (M : ℝ) :=
  ∃ F : ℝ → ℝ, ∃ D : ℝ, 0 ≤ D ∧ D ≤ M ∧
    (∀ z, 0 < z → HasDerivAt F (f z/z) z) ∧
    ∀ z, ValeEnd z → Cleared (lcmUpto d) (F z-D*Real.log z)

theorem vale_prim_add {d : ℕ} {M N : ℝ} {f g : ℝ → ℝ}
    (h : ValePrim d f M) (k : ValePrim d g N) :
    ValePrim d (fun z => f z+g z) (M+N) := by
  obtain ⟨F,C,hc,hC,hF,ht⟩ := h
  obtain ⟨G,D,hd,hD,hG,hu⟩ := k
  refine ⟨fun z => F z+G z,C+D,add_nonneg hc hd,add_le_add hC hD,?_,?_⟩
  · intro z hz
    rw [add_div]
    exact (hF z hz).add (hG z hz)
  intro z hz
  rw [add_mul,add_sub_add_comm]
  exact (ht z hz).add (hu z hz)

theorem vale_prim_mul {d : ℕ} {M : ℝ} {f : ℝ → ℝ}
    (n : ℕ) (h : ValePrim d f M) :
    ValePrim d (fun z => (n:ℝ)*f z) (n*M) := by
  obtain ⟨F,C,hc,hC,hF,ht⟩ := h
  refine ⟨fun z => (n:ℝ)*F z,n*C,by positivity,
    mul_le_mul_of_nonneg_left hC (by positivity),?_,?_⟩
  · intro z hz
    rw [mul_div_assoc]
    exact (hF z hz).const_mul _
  intro z hz
  rw [mul_assoc,←mul_sub]
  simpa only [Int.cast_natCast] using (ht z hz).smul (n:ℤ)

theorem vale_use {d : ℕ} {M N : ℝ} {f g : ℝ → ℝ}
    (h : ValePrim d f M) (he : ∀ z, 0 < z → g z=f z) (hM : M ≤ N) :
    ValePrim d g N := by
  obtain ⟨F,D,h0,hd,hf,hc⟩ := h
  exact ⟨F,D,h0,hd.trans hM,fun z hz => by rw [he z hz]; exact hf z hz,hc⟩

def valeMon (i j : ℕ) (z : ℝ) := (-12*z)^i*(-12/z)^j

theorem vale_mon_end {z : ℝ} (h : ValeEnd z) (i j : ℕ) :
    ∃ w : ℤ, valeMon i j z=w := by
  have ht : ∃ x y : ℤ, -12*z=x ∧ -12/z=y := by
    rcases h with rfl|rfl|rfl
    · exact ⟨-12,-12,by norm_num,by norm_num⟩
    · exact ⟨-16,-9,by norm_num,by norm_num⟩
    exact ⟨-18,-8,by norm_num,by norm_num⟩
  obtain ⟨x,y,hx,hy⟩ := ht
  exact ⟨x^i*y^j,by rw [valeMon,hx,hy];push_cast;rfl⟩

theorem vale_euler (i j : ℕ) : Euler (valeMon i j) ((i:ℝ)-j) := by
  have h1 : Euler (fun z => -12*z) 1 := by
    intro z hz
    convert (hasDerivAt_id' z).const_mul (-12:ℝ) using 1
    field_simp
  have h2 : Euler (fun z => -12/z) (-1) := by
    intro z hz
    convert (hasDerivAt_const z (-12:ℝ)).div (hasDerivAt_id' z) hz.ne' using 1
    field_simp
    ring
  unfold valeMon
  simpa only [mul_one,mul_neg,sub_eq_add_neg] using (h1.pow i).mul (h2.pow j)

theorem vale_mon {d i j : ℕ} (hi : i ≤ d) (hj : j ≤ d) :
    ValePrim d (valeMon i j) (24^(i+j)) := by
  by_cases h : i=j
  · subst j
    refine ⟨fun z => 144^i*Real.log z,144^i,by positivity,?_,?_,fun z _ => ⟨0,by simp⟩⟩
    · rw [←two_mul,pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    intro z hz
    rw [valeMon,←mul_pow,show -12*z*(-12/z)=144 by field_simp;ring,div_eq_mul_inv]
    exact (Real.hasDerivAt_log hz.ne').const_mul _
  let r := (i:ℝ)-j
  have hr : r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  refine ⟨fun z => valeMon i j z/r,0,le_rfl,by positivity,?_,?_⟩
  · intro z hz
    convert ((vale_euler i j) _ hz).div_const r using 1
    change valeMon i j z/z=r*valeMon i j z/z/r
    field_simp
  intro z hz
  obtain ⟨k,hk⟩ := divides_shift hi hj h
  obtain ⟨w,hw⟩ := vale_mon_end hz i j
  change (lcmUpto d:ℝ)=k*r at hk
  exact ⟨k*w,by dsimp only;rw [zero_mul,sub_zero,hw,hk,Int.cast_mul];field_simp⟩
end
end Coverage.Direct
