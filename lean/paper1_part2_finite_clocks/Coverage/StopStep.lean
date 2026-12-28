import Coverage.StopPeriod
import Coverage.StopMath
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

variable (w : StopWalk d x p s a)

def stopSum (k t : ℕ) := ∑ n ∈ range (2^k), atStop w t n
def stopCube (k t : ℕ) := ∑ n ∈ range (2^k), (atStop w t n)^3
def stopOver (k t j : ℕ) := ∑ n ∈ range (2^k), (atStop w t n-j)
def moveOut (t j n : ℕ) := moveAt j (atStop w t n) (atStop w (t+1) n)
def stopMoves (k t j : ℕ) := ∑ n ∈ range (2^k), moveOut w t j n

theorem step_shift (P : type_of% @stop_period_sum) (f : ℕ → ℕ)
    (ht : s≤t) (hk : t≤k) (b : ℕ) :
    (∑ n ∈ range (2^k), f (atStop w t (n+b)))=∑ n ∈ range (2^k), f (atStop w t n) :=
  P (fun i => f (atStop w t i)) (fun i => by rw [stop_period w ht]) hk b

theorem stop_step_of (P : type_of% @stop_pair) (M : type_of% @stop_math)
    (S : type_of% @stop_period_sum) :
    ∀ {d x p k a t s : ℕ}, ∀ w : StopWalk d x p s a, Odd d → s≤t → t<k →
    stopSum w k (t+1)=stopSum w k t ∧
    stopCube w k (t+1)≤stopCube w k t+3*stopSum w k t ∧
    ∀ j, 2*stopOver w k (t+1) j=2*stopOver w k t j+stopMoves w k t j := by
  intro d x p k a t s w hd ht hk
  have hh (n j : ℕ) := M (P w hd ht n) j
  have hf := sum_congr (s₁:=range (2^k)) rfl (fun n _ => (hh n 0).1)
  have hg := sum_le_sum (s:=range (2^k)) (fun n _ => (hh n 0).2.1)
  have hu := step_shift w S (fun n => n) (ht.trans (Nat.le_succ _)) hk (2^t)
  have hv := step_shift w S (fun n => n^3) (ht.trans (Nat.le_succ _)) hk (2^t)
  simp only [sum_add_distrib,←mul_sum,hu,hv] at hf hg
  simp only [Nat.succ_eq_add_one] at hf hg
  unfold stopSum stopCube
  refine ⟨by omega,by omega,?_⟩
  intro j
  have he := sum_congr (s₁:=range (2^k)) rfl (fun n _ => (hh n j).2.2)
  have ht' := step_shift w S (fun n => n-j) (ht.trans (Nat.le_succ _)) hk (2^t)
  unfold stopOver stopMoves moveOut
  rw [sum_add_distrib,ht',←two_mul,sum_add_distrib,←mul_sum] at he
  exact he

theorem stop_step (hd : Odd d) (ht : s≤t) (hk : t<k) :
    stopSum w k (t+1)=stopSum w k t ∧
    stopCube w k (t+1)≤stopCube w k t+3*stopSum w k t ∧
    ∀ j, 2*stopOver w k (t+1) j=2*stopOver w k t j+stopMoves w k t j :=
  stop_step_of stop_pair stop_math stop_period_sum w hd ht hk

end
end Coverage.Shade
