import Coverage.ApSeven
import Coverage.ApWhole
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}

def AllUnits (f : ℕ → ℝ) (d : ℕ) := ∀ x, ¬3∣x → ApGood f d x

theorem ap_units_of (W : type_of% @ap_whole) :
    ∀ {f : ℕ → ℝ} {p : ℕ}, Preserved f → 0<p → AllUnits f (3*p) →
      HPeriod (oddRow f) p := by
  intro f p hf hp h
  apply W hp
  intro i _
  have hu := h (3*i+2) (by omega)
  unfold ApGood HPeriod HNear strand at hu
  unfold strand
  simp only [hf.short_odd]
  convert hu using 1
  funext n
  ring_nf

theorem ap_units (hf : Preserved f) (hp : 0<p) (h : AllUnits f (3*p)) :
    HPeriod (oddRow f) p :=
  ap_units_of ap_whole hf hp h

end
end Coverage.Shade
