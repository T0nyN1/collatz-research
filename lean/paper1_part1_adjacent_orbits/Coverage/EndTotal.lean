import Coverage.EndLayer
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem end_total_of (L : type_of% @end_layer) :
    ∀ {f : ℕ → ℝ}, Light 1 f → Summable (massAt f) ∧
      (∑' k, massAt f k)≤2*total 1 f := by
  intro f h
  have hb (k : ℕ) : (∑ j ∈ range k, massAt f j)≤2*total 1 f := by
    have he := (L f k).trans
      (Summable.sum_le_tsum (range (2^k)) (fun i _ => charge_nn _ _ _) h)
    unfold runSum at he
    unfold total
    linarith [mass_nn f k]
  have hs := summable_of_sum_range_le (mass_nn f) hb
  exact ⟨hs,le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall hb)⟩

theorem end_total (h : Light 1 f) :
    Summable (massAt f) ∧ (∑' k, massAt f k)≤2*total 1 f :=
  end_total_of end_layer h

end
end Coverage.Shade
