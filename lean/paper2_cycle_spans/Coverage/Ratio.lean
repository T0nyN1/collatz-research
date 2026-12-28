import Coverage.HighSum
namespace Coverage.Pay
open Collatz InverseBudget Finset Real

theorem log191 : (193:ℝ)/300 ≤ log (191/100) := by
  have h := log_le_log (by norm_num : (0:ℝ)<(191/100)⁻¹)
    (by norm_num : ((191:ℝ)/100)⁻¹ ≤ (29807/30000)^100)
  rw [log_inv,log_pow] at h
  norm_num at h
  linarith only [h,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<29807/30000)]

theorem single_log {x : ℕ} (hx : 0 < x) :
    log 2 + log (T x) - log x ≤ (↑(x%2):ℝ)*log 3+rate x/3 := by
  have h0 : (0:ℝ)<x := by exact_mod_cast hx
  have h1 : (0:ℝ)<T x := by exact_mod_cast (positive_orbit hx 1 : 0<T x)
  rw [← log_mul (by norm_num) h1.ne']
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · have ht : (2:ℝ)*T x=x := by exact_mod_cast (show 2*T x=x by unfold T;split_ifs;omega)
    simp [rate,ht,h]
  have ht : (2:ℝ)*T x = 3*x+1 := by exact_mod_cast
    (show 2*T x=3*x+1 by unfold T;split_ifs <;>omega)
  have h2 := log_le_sub_one_of_pos (show 0 < (3*x+1)/(3*(x:ℝ)) by positivity)
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) h0.ne',
    show (3*x+1)/(3*(x:ℝ))=(1/x)/3+1 by field_simp;ring] at h2
  simp [rate,h,ht]
  rw [one_div] at h2
  linarith only [h2]

theorem path_log {x : ℕ} (hx : 0<x) (t : ℕ) :
    (t:ℝ)*log 2 + log (orbit T t x) - log x ≤ (odds t x:ℝ)*log 3 + harmonic t x/3 := by
  unfold harmonic
  induction t with
  | zero => simp [odds]
  | succ t ih =>
    rw [odds,orbit_succ',sum_range_succ]
    push_cast
    linarith only [ih,single_log (positive_orbit hx t)]

theorem ratio_of (H : type_of% @high_sum) :
    ∀ {t x : ℕ}, 0 < x → High t x → Simple t x →
      100 * 2^t * orbit T t x < 191 * 3^odds t x * x := by
  intro t x hx hh hs
  have hp : (0:ℝ)<orbit T t x := by exact_mod_cast positive_orbit hx t
  have he : (2:ℝ)^t*orbit T t x < (191/100)*3^odds t x*x := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) hp.ne',log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow]
    linarith only [log191,path_log hx t,H hh hs]
  have hg : (100:ℝ)*2^t*orbit T t x < 191*3^odds t x*x := by linarith only [he]
  exact_mod_cast hg

theorem ratio {t x : ℕ} (hx : 0 < x) (hh : High t x) (hs : Simple t x) :
    100 * 2^t * orbit T t x < 191 * 3^odds t x * x :=
  ratio_of high_sum hx hh hs

end Coverage.Pay
