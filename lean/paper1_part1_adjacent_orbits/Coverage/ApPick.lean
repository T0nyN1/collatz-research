import Coverage.EndLayer
import Coverage.ShadeSpace
import Coverage.ShadeUnit
-- T307 (public copy): import block pruned; removed: Coverage.HarmEqual
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}

def strand (f : ℕ → ℝ) (d x n : ℕ) := f (d*n+x)
def HNear (f g : ℕ → ℝ) := Light 1 (fun n => f n-g n)
def HPeriod (f : ℕ → ℝ) (p : ℕ) := HNear f (fun n => f (n+p))
def ApGood (f : ℕ → ℝ) (d x : ℕ) := HPeriod (strand f d x) 1

theorem ap_pick (h : Light 1 f) (hd : 0<d) (x : ℕ) :
    Light 1 (strand f d x) := by
  unfold Light at *
  have hi : Function.Injective (fun n : ℕ => d*n+x) :=
    fun _ _ e => Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel e)
  refine Summable.of_nonneg_of_le (charge_nn _ _) ?_
    ((h.comp_injective hi).mul_left ((d:ℝ)+x+1))
  intro n
  simp only [Function.comp_apply,charge_one,strand]
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hc : ((d*n+x:ℕ):ℝ)+1 ≤ ((d:ℝ)+x+1)*(n+1) := by
    push_cast
    nlinarith [show 0≤(x:ℝ)*n by positivity,Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) n]
  exact (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans_eq (by ring)

theorem HNear.refl (f : ℕ → ℝ) : HNear f f := by
  unfold HNear Light charge
  simp

theorem HNear.symm (h : HNear f g) : HNear g f := by
  exact Light.cut h (fun n => (abs_sub_comm _ _).le)

theorem HNear.trans {u : ℕ → ℝ} (h : HNear f g) (j : HNear g u) : HNear f u := by
  unfold HNear at *
  simpa only [sub_add_sub_cancel] using h.add j

theorem HNear.pick (h : HNear f g) (hd : 0<d) (x : ℕ) :
    HNear (strand f d x) (strand g d x) :=
  ap_pick h hd x

end
end Coverage.Shade
