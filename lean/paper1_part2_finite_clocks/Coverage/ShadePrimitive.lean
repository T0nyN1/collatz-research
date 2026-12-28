import Coverage.ShadeLinear
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

def runSum (g : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, g j

@[simp] theorem run_zero (g : ℕ → ℝ) : runSum g 0=0 := by simp [runSum]
theorem run_succ (g : ℕ → ℝ) (n : ℕ) : runSum g (n+1)=runSum g n+g n := sum_range_succ _ _

theorem run_scalable (hg : ∀ i, 0≤g i) (p : pairAvg g=g) (t : tripleAvg g=g) :
    Scalable (runSum g) := by
  refine ⟨fun n => sum_nonneg fun j _ => hg j, monotone_nat_of_le_succ ?_,?_,?_⟩
  · intro n;rw [run_succ];exact le_add_of_nonneg_right (hg _)
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have he := congrFun p n
      unfold pairAvg at he
      rw [show 2*(n+1)=2*n+1+1 by omega,run_succ,run_succ,ih,run_succ]
      linarith
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have he := congrFun t n
      unfold tripleAvg at he
      rw [show 3*(n+1)=3*n+1+1+1 by omega,run_succ,run_succ,run_succ,ih,run_succ]
      linarith

theorem shade_primitive_of (L : type_of% @shade_linear) :
    ∀ {g : ℕ → ℝ}, (∀ i, 0≤g i) → pairAvg g=g → tripleAvg g=g → ∀ n, g n=g 0 := by
  intro g hg p t n
  have H := L (run_scalable hg p t)
  have hn := H (n+1)
  rw [run_succ,H n,show runSum g 1=g 0 by simp [runSum]] at hn
  push_cast at hn
  linarith

theorem shade_primitive (hg : ∀ i, 0≤g i) (p : pairAvg g=g) (t : tripleAvg g=g) :
    ∀ n, g n=g 0 := shade_primitive_of shade_linear hg p t

end
end Coverage.Shade
