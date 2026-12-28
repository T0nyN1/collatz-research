import Coverage.ApSeven
import Coverage.ApPair
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}

theorem ap_patch_of (P : type_of% @ap_pair) (S : type_of% @ap_seven) :
    ∀ {f : ℕ → ℝ} {p : ℕ}, Preserved f → Odd p → HPeriod (oddRow f) p →
      HPeriod (oddRow f) 1 := by
  intro f p hf ho h
  have hc : p.Coprime 64 := (Nat.coprime_two_right.mpr ho).pow_right 6
  exact P h hc (by decide : 24<64) (S hf)

theorem ap_patch (hf : Preserved f) (ho : Odd p) (h : HPeriod (oddRow f) p) :
    HPeriod (oddRow f) 1 :=
  ap_patch_of ap_pair ap_seven hf ho h

end
end Coverage.Shade
