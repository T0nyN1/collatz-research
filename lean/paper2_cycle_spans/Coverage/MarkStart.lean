import Coverage.MarkStep
import Coverage.OriginalClock
-- T289 (audit copy): import block pruned; removed: 
namespace Coverage.Mark
open Collatz InverseBudget InverseOpt FirstMerge Ray
noncomputable section

theorem cap_low (x : ℕ) : 23/3 ≤ cap x := by unfold cap;split <;> norm_num
theorem cap_top (x : ℕ) : cap x ≤ 13 := by unfold cap;split <;> norm_num

theorem mark_start_of (A : type_of% @mark_step) :
    ∀ {x : ℕ} {v : ℝ}, Tag x v →
      x%2=1 ∧ (x%9=2 ∨ x%9=8) ∧ 23/3<v ∧ v≤13 ∧ T x%9=8 := by
  intro x v h
  have hu := h.1
  have hv := h.2.1
  have ht := hv.trans (cap_top x)
  have h1 := h.2.2 1 (by decide)
  rw [A 0,lift_zero,show F 1 x=T x from rfl,show F 0 x=x from rfl] at h1
  have ho : x%2=1 := by
    by_contra hn
    rw [ite_eq_left (show x%2=0 by omega)] at h1
    linarith only [ht,h1,cap_low (T x)]
  have hc : cap (T x)=13 := by
    rw [cap,ite_eq_left]
    unfold T;split <;>omega
  rw [hc,ite_eq_right (by omega)] at h1
  have hl : 23/3<v := by linarith
  have ha : x%9=2 ∨ x%9=8 := by
    by_contra hn
    rw [cap,ite_eq_right hn] at hv
    exact hl.not_ge hv
  exact ⟨ho,ha,hl,ht,by unfold T;split <;>omega⟩

theorem mark_start {x : ℕ} {v : ℝ} (h : Tag x v) :
    x%2=1 ∧ (x%9=2 ∨ x%9=8) ∧ 23/3<v ∧ v≤13 ∧ T x%9=8 :=
  mark_start_of mark_step h

theorem unit_forward {x : ℕ} (hu : x%3≠0) (t : ℕ) : F t x%3≠0 := by
  induction t with
  | zero => exact hu
  | succ t ih => rw [F,orbit_succ'];exact Pay.unit_next ih

end
end Coverage.Mark
