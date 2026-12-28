import Coverage.ShadeOften
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

open scoped Classical
variable {P : ℕ → Prop}

theorem hits_bound (P Q : ℕ → Prop) (h : ∀ n, P n → Q n) (k : ℕ) :
    hits P k≤hits Q k := by
  apply card_le_card
  intro n hn
  exact mem_filter.mpr ⟨(mem_filter.mp hn).1,h n (mem_filter.mp hn).2⟩

theorem shade_many_of (S : type_of% @shade_split_root) (O : type_of% @shade_often) :
    ∀ {s : ℝ}, ¬AllReachOne → s<high → ∀ (C : ℝ) (M : ℕ),
    ∃ k, M≤k ∧ C*((2:ℝ)^s)^k < hits splitAt k ∧ hits splitAt k ≤ hits unjoined k := by
  intro s h hs C M
  have hP : ¬LightSet splitAt := fun e => h (S.mpr e)
  have hu : (2:ℝ)^s / radixH < 1 :=
    (div_lt_one radix_pos).mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs)
  have hb := (summable_geometric_of_lt_one
    (div_nonneg (Real.rpow_nonneg (by norm_num) s) radix_pos.le) hu).mul_left C
  obtain ⟨k,hk,he⟩ := O hP _ hb M
  refine ⟨k,hk,?_,hits_bound _ _ split_unjoined k⟩
  unfold dyadic at he
  rw [div_pow,←mul_div_assoc] at he
  exact (div_lt_div_iff_of_pos_right (pow_pos radix_pos k)).mp he

theorem shade_many (h : ¬AllReachOne) (hs : s<high) (C : ℝ) (M : ℕ) :
    ∃ k, M≤k ∧ C*((2:ℝ)^s)^k < hits splitAt k ∧ hits splitAt k ≤ hits unjoined k :=
  shade_many_of shade_split_root shade_often h hs C M

end
end Coverage.Shade
