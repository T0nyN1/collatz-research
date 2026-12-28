import Coverage.EndFades
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem gamma_sweep (g : ℕ → ℝ) (j : ℕ) :
    gamma3 (sweep g j)=sweep (gamma3 g) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [sweep,sweep,←ih]
    funext n
    rw [gamma3,←triple_pair]
    unfold pairAvg gamma3
    ring

theorem sweep_nonneg (hg : ∀ n, 0≤g n) (j n : ℕ) : 0≤sweep g j n := by
  induction j generalizing n with
  | zero => exact hg _
  | succ j ih =>
    rw [sweep,pairAvg]
    exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

theorem end_fixed_of (L : type_of% @end_limit) (F : type_of% @end_fades) :
    ∀ {g : ℕ → ℝ}, (∀ n, 0≤g n) → Summable (massAt (delta g)) → Fades (gamma3 g) →
      (∀ n, 0≤corrected g n) ∧ pairAvg (corrected g)=corrected g ∧
        tripleAvg (corrected g)=corrected g := by
  intro g hg h2 h3
  have hl := L h2
  refine ⟨fun n => ge_of_tendsto (hl n) (Eventually.of_forall (fun j => sweep_nonneg hg j n)),?_,?_⟩
  · funext n
    have he := ((hl (2*n)).add (hl (2*n+1))).div_const (2:ℝ)
    have he' : Tendsto (fun j => sweep g (j+1) n) atTop (𝓝 (pairAvg (corrected g) n)) := he
    exact tendsto_nhds_unique he' ((hl n).comp (tendsto_add_atTop_nat 1))
  · funext n
    have he := (((hl (3*n)).add (hl (3*n+1))).add (hl (3*n+2))).div_const (3:ℝ)
    have hs : Tendsto (fun j => gamma3 (sweep g j) n) atTop (𝓝 0) := by
      simp only [gamma_sweep]
      exact F h3 n
    exact sub_eq_zero.mp (tendsto_nhds_unique (he.sub (hl n)) hs)

theorem end_fixed (hg : ∀ n, 0≤g n) (h2 : Summable (massAt (delta g))) (h3 : Fades (gamma3 g)) :
    (∀ n, 0≤corrected g n) ∧ pairAvg (corrected g)=corrected g ∧
      tripleAvg (corrected g)=corrected g := end_fixed_of end_limit end_fades hg h2 h3

end
end Coverage.Shade
