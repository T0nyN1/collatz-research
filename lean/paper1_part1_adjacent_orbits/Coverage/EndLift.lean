import Coverage.EndRec
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem end_lift_of (R : type_of% @end_rec) :
    ∀ {f : ℕ → ℝ}, (∀ n, f (2*n)=f n) → Fades (fun n => f (2*n+1)) → Fades f := by
  intro f he h
  apply R (mass_nn f) _ h
  intro k
  dsimp only [massAt]
  rw [pow_succ' (2:ℕ),run_pairs,pow_succ' (2:ℝ)]
  unfold runSum
  simp_rw [he]
  rw [sum_add_distrib,←add_div,div_mul_eq_div_div,div_right_comm]

theorem end_lift (he : ∀ n, f (2*n)=f n) (h : Fades (fun n => f (2*n+1))) :
    Fades f := end_lift_of end_rec he h

end
end Coverage.Shade
