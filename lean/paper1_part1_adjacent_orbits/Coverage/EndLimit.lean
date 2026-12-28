import Coverage.EndTail
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

def delta (g : ℕ → ℝ) (n : ℕ) := pairAvg g n-g n
def gamma3 (g : ℕ → ℝ) (n : ℕ) := tripleAvg g n-g n
def corrected (g : ℕ → ℝ) (n : ℕ) := g n+series (delta g) n

theorem shift_delta (g : ℕ → ℝ) (j n : ℕ) :
    sweep (delta g) j n=sweep g (j+1) n-sweep g j n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    change pairAvg (sweep (delta g) j) n=pairAvg (sweep g (j+1)) n-pairAvg (sweep g j) n
    unfold pairAvg
    rw [ih,ih]
    ring

theorem sweep_sum (g : ℕ → ℝ) (n j : ℕ) :
    g n+runSum (fun i => sweep (delta g) i n) j=sweep g j n := by
  induction j with
  | zero => simp [sweep]
  | succ j ih =>
    rw [run_succ,shift_delta]
    linarith

theorem end_limit_of (P : type_of% @end_point) :
    ∀ {g : ℕ → ℝ}, Summable (massAt (delta g)) →
      ∀ n, Tendsto (fun j => sweep g j n) atTop (𝓝 (corrected g n)) := by
  intro g hg n
  have h := ((P hg n).of_abs).hasSum.tendsto_sum_nat
  have ha := (tendsto_const_nhds (x:=g n)).add h
  exact ha.congr' (Eventually.of_forall (sweep_sum g n))

theorem end_limit (hg : Summable (massAt (delta g))) (n : ℕ) :
    Tendsto (fun j => sweep g j n) atTop (𝓝 (corrected g n)) :=
  end_limit_of end_point hg n

end
end Coverage.Shade
