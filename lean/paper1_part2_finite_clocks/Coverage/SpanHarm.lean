import Coverage.SpanCount
import Coverage.ClockRootScale
import Coverage.HarmCount
-- T307 (public copy): imports added (no longer provided through a pruned import chain)
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology InverseOpt
open scoped Classical
variable {d x p k n a b e m i j : ℕ}

variable {t s u v r h l z y N L : ℕ}

variable {A : ℕ} {c : ℕ → ℕ}

def spanCharge (c : ℕ → ℕ) (k : ℕ) : ℝ :=
  if c k≤spanLog k then 1/((k:ℝ)+1) else 0

theorem span_harm_of (C : type_of% @span_count) :
    ∀ {d x p : ℕ} {c : ℕ → ℕ}, 0<d → 0<p → Passes d x p c → Summable (spanCharge c) := by
  intro d x p c hd hp hc
  let N := 2^24+3*p
  unfold Passes at hc
  apply (summable_nat_add_iff N).mp
  refine Summable.of_nonneg_of_le (fun n => by unfold spanCharge;split <;> positivity)
    ?_ (((summable_nat_add_iff N).mpr hc).mul_left (4:ℝ))
  intro n
  let k := n+N
  change spanCharge c k≤4*ratio (late d x p (c k)) k
  unfold spanCharge
  split
  next he =>
    have hk : 2^24≤k := by unfold k N;omega
    have hq : 3*p≤k := by unfold k N;omega
    have h1 := C hd hp hk (span_shift hq) x
    have hv := h1.trans (Nat.mul_le_mul_left (4*k) (hits_bound _ _
      (fun _ => late_mono he) k))
    have h2 : (2:ℝ)^k ≤ 4*k*(hits (late d x p (c k)) k:ℝ) := by exact_mod_cast hv
    unfold ratio
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    clear_value k
    linarith only [h2,Nat.cast_nonneg (α:=ℝ) (hits (late d x p (c k)) k)]
  exact mul_nonneg (by norm_num) (ratio_nn _ _)

theorem span_harm (hd : 0<d) (hp : 0<p) (hc : Passes d x p c) :
    Summable (spanCharge c) :=
  span_harm_of span_count hd hp hc

end
end Coverage.Shade
