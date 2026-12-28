import Coverage.EndPoint
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem end_tail_of (S : type_of% @end_sweep) (P : type_of% @end_point) :
    ∀ {f : ℕ → ℝ}, Summable (massAt f) →
      (∀ k, massAt (series f) k≤∑' j, massAt f (j+k)) ∧ Fades (series f) := by
  intro f h
  have he (k : ℕ) : massAt (series f) k≤∑' j, massAt f (j+k) := by
    let a (i j : ℕ) := |sweep f j i|/(2:ℝ)^k
    have ha (i : ℕ) : Summable (a i) := (P h i).div_const _
    have hn (i : ℕ) : |series f i|/(2:ℝ)^k ≤ ∑' j, a i j := by
      unfold a
      simp only [div_eq_mul_inv,(P h i).tsum_mul_right]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hs : Summable (fun j => ‖sweep f j i‖) := by
        simpa only [Real.norm_eq_abs] using P h i
      simpa only [series,Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs
    have hs : Summable (fun j => massAt (sweep f j) k) :=
      Summable.of_nonneg_of_le (fun _ => mass_nn _ _) (S f k) ((summable_nat_add_iff k).mpr h)
    apply le_trans _ (hs.tsum_le_tsum (S f k) ((summable_nat_add_iff k).mpr h))
    unfold massAt runSum
    simp_rw [sum_div]
    change _ ≤ ∑' j, ∑ i ∈ range (2^k), a i j
    rw [Summable.tsum_finsetSum (f:=a) (fun i _ => ha i)]
    exact sum_le_sum (fun i _ => hn i)
  exact ⟨he,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_sum_nat_add (massAt f)) (mass_nn _) he⟩

theorem end_tail (h : Summable (massAt f)) :
    (∀ k, massAt (series f) k≤∑' j, massAt f (j+k)) ∧ Fades (series f) :=
  end_tail_of end_sweep end_point h

end
end Coverage.Shade
