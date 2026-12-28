import Coverage.ShadeGrow
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem stake_summable (hf : Light corePower f) : Summable (stake f) := by
  unfold Light at hf
  apply Summable.of_nonneg_of_le (stake_nn f) _ (hf.mul_left 1048576)
  intro n
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (credit_small n).le) (charge_nn _ _ _)

theorem stake_pos (L : type_of% @shade_ledger) {n : ℕ} (hu : n%3≠0) (hf : f n≠0) :
    0<stake f n := by
  have hv : 0<credit n := Nat.pos_of_ne_zero (fun e => hu ((L n).1.mp e))
  exact mul_pos (Nat.cast_pos.mpr hv) (div_pos (abs_pos.mpr hf) (toll_pos _ _))

theorem stake_reached (L : type_of% @shade_ledger) {n N : ℕ}
    (hu : n%3≠0) (hf : f n≠0) (hn : n<N) : 0<runSum (stake f) N :=
  (stake_pos L hu hf).trans_le (single_le_sum (fun i _ => stake_nn f i) (mem_range.mpr hn))

theorem shade_kill_of (L : type_of% @shade_ledger) (G : type_of% @shade_grow) :
    ∀ {f : ℕ → ℝ}, Preserved f → Light corePower f → ∀ x, 0<x → f x=0 := by
  intro f h hf
  have hw := stake_summable hf
  have clear (n : ℕ) (hu : n%3≠0) : f n=0 := by
    by_contra hh
    have hp := stake_reached L hu hh (Nat.lt_succ_self n)
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((∑' i, stake f i)/runSum (stake f) (n+1)) growth_gt
    rw [div_lt_iff₀ hp] at hj
    have he := (G h (n+1)).2 j
    exact (hj.trans_le he).not_ge
      (hw.sum_le_tsum (range _) (fun i _ => stake_nn f i))
  intro x hx
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [←h x]
    rcases Nat.mod_two_eq_zero_or_one x with he|he
    · exact ih (T x) (by unfold T;split <;> omega) (by unfold T;split <;> omega)
    · exact clear (T x) (by unfold T;split <;> omega)

theorem shade_kill (h : Preserved f) (hf : Light corePower f) :
    ∀ x, 0<x → f x=0 := shade_kill_of shade_ledger shade_grow h hf

end
end Coverage.Shade
