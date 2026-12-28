import Coverage.ShadeExcess
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem shade_stop_of (L : type_of% @shade_ledger) (G : type_of% @shade_grow)
    (E : type_of% @shade_excess) :
    ∀ {f : ℕ → ℝ}, Preserved f → Light high f → ∀ n, 0<n → f n=0 := by
  intro f h hf
  have clear (x : ℕ) (hu : x%3≠0) : f x=0 := by
    by_contra hh
    let N := x+1
    have hp : 0<runSum (stake f) N := stake_reached L hu hh (Nat.lt_succ_self x)
    have hr : 1<growth/(2:ℝ)^margin := (one_lt_div (by positivity)).mpr E.1
    let c := (N:ℝ)^margin*(1048576*total high f)
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (c/runSum (stake f) N) hr
    rw [div_lt_iff₀ hp,div_pow,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at hj
    have he := ((G h N).2 j).trans (E.2 hf (2^j*N))
    have eq : ((↑(2^j*N:ℕ):ℝ))^margin*(1048576*total high f) =
        c*((2:ℝ)^margin)^j := by
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity),
        ←Real.rpow_natCast_mul (by norm_num),mul_comm _ margin,
        Real.rpow_mul_natCast (by norm_num)]
      unfold c
      ring
    exact hj.not_ge (he.trans_eq eq)
  intro x hx
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rw [←h x]
    rcases Nat.mod_two_eq_zero_or_one x with he|he
    · exact ih (T x) (by unfold T;split <;> omega) (by unfold T;split <;> omega)
    · exact clear (T x) (by unfold T;split <;> omega)

theorem shade_stop (h : Preserved f) (hf : Light high f) :
    ∀ n, 0<n → f n=0 := shade_stop_of shade_ledger shade_grow shade_excess h hf

end
end Coverage.Shade
