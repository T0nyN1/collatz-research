import Coverage.ShadePrefix
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

open scoped Classical
variable {P : ℕ → Prop}

theorem shade_often_of (H : type_of% @shade_prefix) :
    ∀ {P : ℕ → Prop}, ¬LightSet P → ∀ b : ℕ → ℝ, Summable b →
      ∀ M, ∃ k, M≤k ∧ b k < dyadic P k := by
  intro P h b hb M
  by_contra! he
  apply h
  apply H
  apply (summable_nat_add_iff M).mp
  exact Summable.of_nonneg_of_le (fun n => dyadic_nn _ _)
    (fun n => he (n+M) (by omega)) ((summable_nat_add_iff M).mpr hb)

theorem shade_often (h : ¬LightSet P) (b : ℕ → ℝ) (hb : Summable b)
    (M : ℕ) : ∃ k, M≤k ∧ b k < dyadic P k :=
  shade_often_of shade_prefix h b hb M

end
end Coverage.Shade
