import Coverage.Slack
import Coverage.MarkStart
import Coverage.MarkStep
-- T289 (audit copy): import block pruned; removed: Coverage.MarkCost
namespace Coverage.Mark
open Collatz InverseBarrier InverseBudget InverseOpt FirstMerge Ray Pay Real
noncomputable section

theorem gain_slack {x : ℕ} (hx : 0<x) (t : ℕ) :
    gain t x * x ≤ F t x ∧
      3*((F t x:ℝ)-gain t x*x) ≤ harmonic t x * F t x := by
  have hy : (0:ℝ)<F t x := by exact_mod_cast (positive_orbit hx t : 0 < F t x)
  have hr : gain t x * x ≤ F t x := by
    rw [gain_eq,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (F t x:ℝ)]
    exact_mod_cast base_growth t x
  refine ⟨hr,?_⟩
  have h := log_le_sub_one_of_pos (show 0 < gain t x * x / F t x by
    have := gain_pos t x;positivity)
  have hl : log (gain t x * x / F t x)= -slack t x := by
    rw [gain_eq,log_div (by positivity) hy.ne',log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity),log_pow,log_pow]
    unfold slack Sep.delta F
    ring
  rw [hl] at h
  have hh : 1-harmonic t x/3 ≤ gain t x * x / F t x := by
    linarith only [h,slack_hi (t:=t) hx]
  linarith only [(le_div_iff₀ hy).mp hh]

theorem scale {x : ℕ} {v : ℝ} (hx : 0<x) (hv : 0≤v) (ht : v≤3*x) (t : ℕ) :
    v/x ≤ lift t x v / F t x ∧
    lift t x v / F t x ≤ v/x + harmonic t x := by
  have hy : (0:ℝ)<F t x := by exact_mod_cast (positive_orbit hx t : 0 < F t x)
  have hx' : (0:ℝ)<x := by exact_mod_cast hx
  obtain ⟨h1,h2⟩ := gain_slack hx t
  constructor
  · rw [div_le_div_iff₀ hx' hy,lift]
    linarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ht)]
  rw [div_le_iff₀ hy,lift,add_mul,div_mul_eq_mul_div]
  have h3 : gain t x * v ≤ v * F t x / x := by
    rw [le_div_iff₀ hx']
    linarith only [mul_le_mul_of_nonneg_left h1 hv]
  linarith only [h2,h3]

theorem gate {x : ℕ} {v : ℝ} (h : Tag x v) : 0<v ∧ v≤13 := by
  obtain ⟨_,_,hl,ht,_⟩ := mark_start h
  exact ⟨by linarith,ht⟩

theorem room (C : type_of% @low_check) {x : ℕ} (h : Bad x) : 13≤(x:ℝ) := by
  exact_mod_cast le_trans (by decide : 13≤M) (low_floor C h)

theorem inherits {x a t s : ℕ} {v w : ℝ} (hx : Bad x)
    (he : Meet x v t a w s) : Bad a :=
  bad_back (t:=s) (x:=a) (by change Bad (F s a);rw [←he.1];exact hx.along t)

theorem common_scale (C : type_of% @low_check) {x a t s : ℕ} {v w : ℝ}
    (hx : Bad x) (h : Tag x v) (g : Tag a w) (he : Meet x v t a w s) :
    v/x ≤ 13/(a:ℝ)+harmonic s a := by
  have ha := inherits hx he
  have hv := gate h
  have hw := gate g
  have h1 := (scale hx.1 hv.1.le (by linarith only [hv.2,room C hx]) t).1
  rw [he.1,he.2] at h1
  exact h1.trans ((scale ha.1 hw.1.le (by linarith only [hw.2,room C ha]) s).2.trans
    (add_le_add_left (div_le_div_of_nonneg_right hw.2 (Nat.cast_nonneg _)) _))

end
end Coverage.Mark
