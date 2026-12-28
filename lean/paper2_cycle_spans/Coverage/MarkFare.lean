import Collatz.Basic.Defs
import Coverage.LogForm
import Coverage.LowCheck
import Coverage.MarkScale
import Coverage.MarkStart
import Coverage.MarkStep
import Coverage.Shift
import Coverage.Slack
import FirstMerge.Score
import InverseBarrier
import InverseBudget
import InverseOpt
-- T289 (audit copy): import block pruned; removed: Coverage.MarkTop
namespace Coverage.Mark
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Ray Pay Real
noncomputable section

def ink (x : ℕ) (z : ℝ) := 3*(x:ℝ)*(1-exp (-z))
def edge (x : ℕ) (v : ℝ) := -log (1-v/(3*x))
def roof (x : ℕ) := edge x (cap x)

theorem ink_mono {x : ℕ} (hx : 0<x) : StrictMono (ink x) := by
  intro a b hab
  exact mul_lt_mul_of_pos_left
    (sub_lt_sub_left (exp_lt_exp.mpr (neg_lt_neg hab)) _) (by positivity)

theorem ink_edge {x : ℕ} {v : ℝ} (hx : 0<x) (hv : v<3*x) : ink x (edge x v)=v := by
  have h : 0<1-v/(3*x) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hv)
  rw [ink,edge,neg_neg,exp_log h,sub_sub_cancel,mul_div_cancel₀ _ (by positivity)]

theorem ink_roof {x : ℕ} (hx : Bad x) : ink x (roof x)=cap x :=
  ink_edge hx.1 (by linarith only [room low_check hx,cap_top x])

@[simp] theorem fare_zero (x : ℕ) : slack 0 x=0 := by simp [slack,Sep.delta,orbit,odds]

theorem fare_join (t s x : ℕ) :
    slack (t+s) x=slack t x + slack s (F t x) := by
  unfold slack Sep.delta F
  rw [odds_join,orbit_join]
  push_cast
  ring

theorem fare_mono {x : ℕ} (hx : 0<x) : Monotone (fun t => slack t x) := by
  intro t u hu
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hu
  dsimp
  rw [fare_join]
  exact le_add_of_nonneg_right (slack_nn (posF hx t))

theorem exp_fare {x : ℕ} (hx : 0<x) (t : ℕ) :
    (F t x:ℝ)*exp (-slack t x)=gain t x*x := by
  have hy : (0:ℝ)<F t x := by exact_mod_cast posF hx t
  have hg := gain_pos t x
  have he : log (gain t x * x / F t x)= -slack t x := by
    rw [gain_eq,log_div (by positivity) hy.ne',log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_pow,log_pow]
    unfold slack Sep.delta F
    ring
  rw [←he,exp_log (by positivity),mul_div_cancel₀ _ hy.ne']

theorem mark_fare {x : ℕ} (hx : 0<x) (t : ℕ) (z : ℝ) :
    lift t x (ink x z)=ink (F t x) (z+slack t x) := by
  rw [lift,ink,ink,neg_add,exp_add]
  linarith only [congrArg (fun r : ℝ => exp (-z)*r) (exp_fare hx t)]


end
end Coverage.Mark
