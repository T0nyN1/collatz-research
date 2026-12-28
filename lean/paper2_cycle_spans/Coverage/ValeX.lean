import Coverage.ValeMon
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def valeX (z : ℝ) := -12*z+(-12/z)

theorem vale_twisted (M : type_of% @vale_mon) {d i j t : ℕ}
    (hi : i+t ≤ d) (hj : j+t ≤ d) :
    ValePrim d (fun z => valeMon i j z*valeX z^t) (24^(i+j)*48^t) := by
  induction t generalizing i j with
  | zero => simpa only [pow_zero,mul_one] using M (i:=i) (j:=j) hi hj
  | succ t ih =>
    have hl := ih (i:=i+1) (j:=j) (by omega) (by omega)
    have hr := ih (i:=i) (j:=j+1) (by omega) (by omega)
    apply vale_use (vale_prim_add hl hr)
    · intro z _
      simp only [valeMon,valeX,pow_succ]
      ring
    rw [show i+1+j=i+j+1 by omega,←Nat.add_assoc i j 1,pow_succ,pow_succ 48 t]
    exact le_of_eq (by ring)

theorem vale_x_of (M : type_of% @vale_mon) {d i : ℕ} (hi : i ≤ d) :
    ValePrim d (fun z => valeX z^i) (48^i) := by
  simpa [valeMon] using vale_twisted M (i:=0) (j:=0) (t:=i) (d:=d) (by omega) (by omega)

theorem vale_x {d i : ℕ} (hi : i ≤ d) :
    ValePrim d (fun z => valeX z^i) (48^i) :=
  vale_x_of vale_mon hi
end
end Coverage.Direct
