import Coverage.SpanHarm
import Coverage.SpanSparse
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

variable {A : ℕ} {c : ℕ → ℕ}

theorem span_necessary_of (H : type_of% @span_harm) :
    ∀ {d x p : ℕ} {c : ℕ → ℕ}, 0<d → 0<p → Passes d x p c →
      ∀ M, ∃ k, M≤k ∧ spanLog k<c k := by
  intro d x p c hd hp hc M
  by_contra! h
  have hs : Summable (fun k : ℕ => 1/((k:ℝ)+1)) := by
    apply (H hd hp hc).congr_atTop
    exact eventually_atTop.mpr ⟨M,fun k hk => by simp only [spanCharge,ite_eq_left (h k hk)]⟩
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by
    simpa only [Nat.cast_add,Nat.cast_one] using hs))

theorem span_necessary (hd : 0<d) (hp : 0<p) (hc : Passes d x p c) (M : ℕ) :
    ∃ k, M≤k ∧ spanLog k<c k :=
  span_necessary_of span_harm hd hp hc M

end
end Coverage.Shade
