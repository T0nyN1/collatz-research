import Coverage.ApPick
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}

def oddRow (f : ℕ → ℝ) (n : ℕ) := f (2*n+1)

theorem Preserved.fold_two (hf : Preserved f) (n : ℕ) : f (2*n)=f n := by
  rw [←hf (2*n),show T (2*n)=n by unfold T;split <;> omega]

theorem Preserved.short_odd (hf : Preserved f) (n : ℕ) : oddRow f n=f (3*n+2) := by
  unfold oddRow
  rw [←hf (2*n+1),show T (2*n+1)=3*n+2 by unfold T;split <;> omega]

theorem ap_seven (hf : Preserved f) (n : ℕ) :
    oddRow f (64*n+24)=oddRow f (64*n+24+1) := by
  apply Eq.trans (b:=f (27*n+11))
  · calc
    _ = f (128*n+49) := by unfold oddRow;congr 1;omega
    _ = f (192*n+74) := by rw [←hf (128*n+49),show T (128*n+49)=192*n+74 by unfold T;split <;> omega]
    _ = f (96*n+37) := by rw [←hf (192*n+74),show T (192*n+74)=96*n+37 by unfold T;split <;> omega]
    _ = f (144*n+56) := by rw [←hf (96*n+37),show T (96*n+37)=144*n+56 by unfold T;split <;> omega]
    _ = f (72*n+28) := by rw [←hf (144*n+56),show T (144*n+56)=72*n+28 by unfold T;split <;> omega]
    _ = f (36*n+14) := by rw [←hf (72*n+28),show T (72*n+28)=36*n+14 by unfold T;split <;> omega]
    _ = f (18*n+7) := by rw [←hf (36*n+14),show T (36*n+14)=18*n+7 by unfold T;split <;> omega]
    _ = f (27*n+11) := by rw [←hf (18*n+7),show T (18*n+7)=27*n+11 by unfold T;split <;> omega]
  symm
  calc
    _ = f (128*n+51) := by unfold oddRow;congr 1;omega
    _ = f (192*n+77) := by rw [←hf (128*n+51),show T (128*n+51)=192*n+77 by unfold T;split <;> omega]
    _ = f (288*n+116) := by rw [←hf (192*n+77),show T (192*n+77)=288*n+116 by unfold T;split <;> omega]
    _ = f (144*n+58) := by rw [←hf (288*n+116),show T (288*n+116)=144*n+58 by unfold T;split <;> omega]
    _ = f (72*n+29) := by rw [←hf (144*n+58),show T (144*n+58)=72*n+29 by unfold T;split <;> omega]
    _ = f (108*n+44) := by rw [←hf (72*n+29),show T (72*n+29)=108*n+44 by unfold T;split <;> omega]
    _ = f (54*n+22) := by rw [←hf (108*n+44),show T (108*n+44)=54*n+22 by unfold T;split <;> omega]
    _ = f (27*n+11) := by rw [←hf (54*n+22),show T (54*n+22)=27*n+11 by unfold T;split <;> omega]

end
end Coverage.Shade
