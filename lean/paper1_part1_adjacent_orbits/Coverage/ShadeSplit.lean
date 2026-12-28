import Coverage.ShadeEdge
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

theorem third_count (v : ℕ → ℝ) (N : ℕ) :
    runSum (third v) N=runSum (fun i => v (2*i+1)) (N/3) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [run_succ,ih]
    by_cases h : N%3=2
    · rw [show (N+1)/3=N/3+1 by omega,run_succ]
      simp only [third,h,ite_true,show (2*N-1)/3=2*(N/3)+1 by omega]
    · rw [show (N+1)/3=N/3 by omega]
      simp only [third,h,ite_false,add_zero]

theorem pair_count (v : ℕ → ℝ) (N : ℕ) :
    runSum v (2*N)=runSum (fun i => v (2*i)) N+runSum (fun i => v (2*i+1)) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1)=2*N+1+1 by omega,run_succ,run_succ,ih,run_succ,run_succ]
    ring

theorem run_mono (hp : ∀ i, 0≤f i) : Monotone (runSum f) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [run_succ]
  exact le_add_of_nonneg_right (hp _)

theorem shade_split (hp : ∀ i, 0≤f i) (N : ℕ) :
    runSum (fun i => f (2*i)+third f i) N ≤ runSum f (2*N) := by
  have h : runSum (fun i => f (2*i)+third f i) N =
      runSum (fun i => f (2*i)) N+runSum (third f) N := sum_add_distrib
  rw [h,third_count,pair_count]
  exact add_le_add_right (run_mono (f:=fun j => f (2*j+1)) (fun j => hp _) (by omega)) _

end
end Coverage.Shade
