import Coverage.ShadeSplit
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

def growth : ℝ := 10009/10000

theorem growth_gt : 1<growth := by norm_num [growth]

theorem shade_grow_of (E : type_of% @shade_edge) (S : type_of% @shade_split) :
    ∀ {f : ℕ → ℝ}, Preserved f → ∀ N,
      (9:ℝ)/10000*runSum (stake f) N ≤ runSum (stake f) (2*N)-runSum (stake f) N ∧
      ∀ j : ℕ, growth^j*runSum (stake f) N ≤ runSum (stake f) (2^j*N) := by
  intro f hf
  have step (x : ℕ) : growth*runSum (stake f) x≤runSum (stake f) (2*x) := by
    have h := sum_le_sum (s:=range x) (fun n _ => E hf n)
    rw [←mul_sum,←mul_sum] at h
    have ha := S (stake_nn f) x
    unfold runSum at ha ⊢
    unfold growth
    linarith
  intro N
  constructor
  · have h := step N
    unfold growth at h
    linarith
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ' 2,mul_assoc,mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (zero_le_one.trans growth_gt.le)).trans (step _)

theorem shade_grow (hf : Preserved f) (N : ℕ) :
    (9:ℝ)/10000*runSum (stake f) N ≤ runSum (stake f) (2*N)-runSum (stake f) N ∧
    ∀ j : ℕ, growth^j*runSum (stake f) N ≤ runSum (stake f) (2^j*N) :=
  shade_grow_of shade_edge shade_split hf N

end
end Coverage.Shade
