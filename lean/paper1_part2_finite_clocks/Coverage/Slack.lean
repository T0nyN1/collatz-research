import Coverage.HighDecay
import Coverage.Measure
namespace Coverage.Pay
open Collatz InverseBudget Real

noncomputable section

def slack (t x : ℕ) := log (orbit T t x) + Sep.delta t (odds t x) - log x

theorem slack_nn {t x : ℕ} (hx : 0 < x) : 0 ≤ slack t x := by
  have h : (3:ℝ)^odds t x * x ≤ 2^t * orbit T t x := by
    exact_mod_cast (show 3^odds t x * x ≤ 2^t * orbit T t x by rw [expansion];omega)
  have ha : (0:ℝ) < orbit T t x := by exact_mod_cast positive_orbit hx t
  have hb := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) ha.ne',log_pow,log_pow] at hb
  unfold slack Sep.delta
  linarith only [hb]

theorem slack_hi {t x : ℕ} (hx : 0 < x) : slack t x ≤ harmonic t x/3 := by
  unfold slack Sep.delta
  linarith only [path_log hx t]

theorem rho_block (B : ℕ) : rho^(21*B) ≤ 1/2^B := by
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg rho_pos.le _) rho_21 B).trans
    (by rw [div_pow,one_pow])

theorem margin (H : type_of% @high_decay) {B t x : ℕ} (hB : 1 ≤ B)
    (hx : 0<x) (hh : HighAt (21*B) t x) (hs : OddSimple t x) :
    3*slack t x ≤ 128/2^B := by
  have h := H (by omega : 16≤21*B) hh hs
  rw [show (128:ℝ)/2^B=128*(1/2^B) by ring]
  linarith only [slack_hi (t:=t) hx,h,rho_block B]

/-- The start coordinates differ by at most one part in 2^B. -/
def Near (B x a : ℕ) := 2^B*x ≤ (2^B+1)*a

theorem log_near {B x a : ℕ} (hx : 0<x) (ha : 0<a) (h : Near B x a) :
    log x - log a ≤ 1/2^B := by
  have hr : (2:ℝ)^B * x ≤ (2^B+1) * a := by unfold Near at h;exact_mod_cast h
  rw [←log_div (by positivity) (by positivity)]
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  field_simp
  linarith only [hr]

theorem delta_le (H : type_of% @high_decay) {B t x s a : ℕ} (hB : 1 ≤ B)
    (hx : 0<x) (ha : 0<a) (hh : HighAt (21*B) t x) (hs : OddSimple t x)
    (he : orbit T t x=orbit T s a) (hc : Near B x a) :
    Sep.delta t (odds t x)-Sep.delta s (odds s a) ≤ 44/2^B := by
  have h1 := margin H hB hx hh hs
  have h2 := slack_nn (t:=s) ha
  unfold slack at h1 h2
  rw [he] at h1
  have h3 := log_near hx ha hc
  have h4 : (0:ℝ) ≤ 1/2^B := by positivity
  rw [show (128:ℝ)/2^B=128*(1/2^B) by ring] at h1
  rw [show (44:ℝ)/2^B=44*(1/2^B) by ring]
  linarith only [h1,h2,h3,h4]

end
end Coverage.Pay
