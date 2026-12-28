import Coverage.ValePrimed
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def valeAxis (z : ℝ) := 24-valeX z

theorem vale_incr {z w : ℝ} (hz : 1 ≤ z) (h : z < w) :
    valeAxis z < valeAxis w := by
  have hp : 0 < z := by linarith
  have hw : 0 < w := by linarith
  have ht : 1 < z*w := lt_of_lt_of_le (by linarith : 1 < w)
    (le_mul_of_one_le_left hw.le hz)
  have hd : valeAxis w-valeAxis z = 12*(w-z)*(z*w-1)/(z*w) := by
    unfold valeAxis valeX
    field_simp
    ring
  apply lt_of_sub_pos
  rw [hd]
  exact div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by positivity)

theorem vale_cubic {x : ℝ} (h : -1 ≤ x) : x-x^3 ≤ 2/5 := by
  linarith only [mul_nonneg (show 0 ≤ x+1 by linarith) (sq_nonneg (x-3/5)),
    sq_nonneg (x-2/5)]

theorem vale_shape {z : ℝ} (hz : 1 < z) (he : z < 3/2) :
    |valeG z| ≤ 1/120 ∧ -1225 < valeZ z ∧ valeZ z < -1176 ∧
    (z < 4/3 → 0 < valeG z ∧ valeZ z < -1200) ∧
    (4/3 < z → valeG z < 0 ∧ -1200 < valeZ z) := by
  have hl : 48 < valeAxis z := by
    rw [←show valeAxis 1=48 by norm_num [valeAxis,valeX]]
    exact vale_incr le_rfl hz
  have hu : valeAxis z < 50 := by
    rw [←show valeAxis (3/2)=50 by norm_num [valeAxis,valeX]]
    exact vale_incr hz.le he
  have h4 : valeAxis (4/3)=49 := by norm_num [valeAxis,valeX]
  have h0 : 0 < valeAxis z := by linarith
  have h1 : valeAxis z * valeZ z = -58800 := by
    unfold valeAxis
    linarith only [vale_cross (by linarith : 0<z)]
  have h2 : valeAxis z*valeG z = (valeAxis z-48)*(valeAxis z-49)*(valeAxis z-50) := by
    unfold valeG valeAxis
    linarith only [vale_cross (by linarith : 0<z)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have h3 := vale_cubic (x:=valeAxis z-49) (by linarith)
    have h5 := vale_cubic (x:=49-valeAxis z) (by linarith)
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_left _ h0 <;> linarith only [hl,h2,h3,h5]
  · apply lt_of_mul_lt_mul_left _ h0.le
    linarith only [hl,h1]
  · apply lt_of_mul_lt_mul_left _ h0.le
    linarith only [hu,h1]
  · intro h
    have hh := (vale_incr hz.le h).trans_eq h4
    constructor
    · apply pos_of_mul_pos_right _ h0.le
      rw [h2,mul_assoc]
      exact mul_pos (sub_pos.mpr hl)
        (mul_pos_of_neg_of_neg (sub_neg.mpr hh) (sub_neg.mpr hu))
    apply lt_of_mul_lt_mul_left _ h0.le
    linarith only [hh,h1]
  intro h
  have hh := h4.symm.trans_lt (vale_incr (by norm_num) h)
  constructor
  · apply lt_of_mul_lt_mul_left _ h0.le
    rw [h2,mul_zero]
    exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hh)) (sub_neg.mpr hu)
  apply lt_of_mul_lt_mul_left _ h0.le
  linarith only [hh,h1]
end
end Coverage.Direct
