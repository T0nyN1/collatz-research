import Coverage.ArcMass
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Finset

def arcFactor4 (η : ℝ) := (η^1-1)*(η^2-1)*(η^3-1)*(η^5-1)
def arcFactor6 (η : ℝ) := (η^1-1)*(η^1-1)*(η^2-1)*(η^3-1)*(η^4-1)*(η^5-1)

theorem arc_pow_diff {q k : ℕ} {η : ℝ} (e : ArcRoot q η) :
    η^k-1 ≤ k*η^k*(η-1) := by
  rw [←geom_sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by linarith [e.one])
  calc
    _ ≤ ∑ _r ∈ range k, η^k := sum_le_sum fun r hr =>
      pow_le_pow_right₀ e.one.le (mem_range.mp hr).le
    _ = _ := by simp

theorem arc_small_power {q k : ℕ} {η : ℝ} (e : ArcRoot q η) (hk : 0 < k) :
    0 < η^k-1 ∧ (q:ℝ)*(η^k-1) ≤ k*η^k := by
  have h := one_add_mul_le_pow (by linarith [e.one] : -2 ≤ η-1) q
  rw [show 1+(η-1)=η by ring,e.eq] at h
  have ht : 0 < η := lt_trans zero_lt_one e.one
  refine ⟨sub_pos.mpr (one_lt_pow₀ e.one hk.ne'),?_⟩
  calc
    _ ≤ q*(k*η^k*(η-1)) :=
      mul_le_mul_of_nonneg_left (arc_pow_diff e) (by positivity)
    _ = (k*η^k)*(q*(η-1)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (by linarith only [h])

theorem arc_scale {q : ℕ} {η : ℝ} (e : ArcRoot q η) (hq : 16 ≤ q) :
    (0 < arcFactor4 η ∧ (q:ℝ)^4*arcFactor4 η ≤ 60) ∧
    (0 < arcFactor6 η ∧ (q:ℝ)^6*arcFactor6 η ≤ 240) := by
  have he := e.one
  have he' : 0 < η := by linarith
  obtain ⟨p1,h1⟩ := arc_small_power e (by decide : 0 < 1)
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h1
  obtain ⟨p2,h2⟩ := arc_small_power e (by decide : 0 < 2)
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h2
  obtain ⟨p3,h3⟩ := arc_small_power e (by decide : 0 < 3)
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h3
  obtain ⟨p4,h4⟩ := arc_small_power e (by decide : 0 < 4)
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h4
  obtain ⟨p5,h5⟩ := arc_small_power e (by decide : 0 < 5)
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h5
  unfold arcFactor4 arcFactor6
  refine ⟨⟨by positivity,?_⟩,⟨by positivity,?_⟩⟩
  · calc
      _ = ((q:ℝ)*(η^1-1))*((q:ℝ)*(η^2-1))*((q:ℝ)*(η^3-1))*((q:ℝ)*(η^5-1)) := by ring
      _ ≤ ((1:ℝ)*η^1)*((2:ℝ)*η^2)*((3:ℝ)*η^3)*((5:ℝ)*η^5) := by
        gcongr
      _ = 30*η^11 := by ring
      _ ≤ _ := by linarith only [(arc_root_range e (by omega : 11 ≤ q)).2]
  · calc
      _ = ((q:ℝ)*(η^1-1))*((q:ℝ)*(η^1-1))*((q:ℝ)*(η^2-1))*((q:ℝ)*(η^3-1))*((q:ℝ)*(η^4-1))*((q:ℝ)*(η^5-1)) := by ring
      _ ≤ ((1:ℝ)*η^1)*((1:ℝ)*η^1)*((2:ℝ)*η^2)*((3:ℝ)*η^3)*((4:ℝ)*η^4)*((5:ℝ)*η^5) := by
        gcongr
      _ = 120*η^16 := by ring
      _ ≤ _ := by linarith only [(arc_root_range e (by omega : 16 ≤ q)).2]
end
end Coverage.Direct
