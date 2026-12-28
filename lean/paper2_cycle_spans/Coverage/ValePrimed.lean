import Coverage.ValeMixed
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

def valeG (z : ℝ) := valeX z^2+99*valeX z+4250+2*valeZ z
def valeK (n : ℕ) : ℕ := if n%2=0 then 1200 else 1176
def valeC (n : ℕ) (z : ℝ) := (valeK n:ℝ)+valeZ z
def valeForm (n : ℕ) (z : ℝ) := valeG z^n*valeC n z

set_option maxHeartbeats 1200000 in
theorem vale_power (M : type_of% @vale_mixed) {d i j n : ℕ}
    (hi : i+2*n ≤ d) (hj : 2*(j+n) ≤ d+1) :
    ValePrim d (fun z => valeX z^i * valeZ z^j * valeG z^n) (48^i * 2450^j * 16206^n) := by
  induction n generalizing i j with
  | zero =>
    simp only [pow_zero,mul_one]
    exact M (by omega) (by omega)
  | succ n ih =>
    have h1 := ih (i:=i+2) (j:=j) (by omega) (by omega)
    have h2 := ih (i:=i+1) (j:=j) (by omega) (by omega)
    have h3 := ih (i:=i) (j:=j) (by omega) (by omega)
    have h4 := ih (i:=i) (j:=j+1) (by omega) (by omega)
    apply vale_use (vale_prim_add (vale_prim_add
      (vale_prim_add h1 (vale_prim_mul 99 h2)) (vale_prim_mul 4250 h3)) (vale_prim_mul 2 h4))
    · intro z _
      push_cast
      rw [pow_succ (valeG z) n]
      unfold valeG
      ring
    push_cast
    exact le_of_eq (by ring)

theorem vale_primed_of (M : type_of% @vale_mixed) (n : ℕ) :
    ValePrim (2*n+1) (valeForm n) (3650*16206^n) := by
  have ha := vale_power M (i:=0) (j:=0) (n:=n) (d:=2*n+1) (by omega) (by omega)
  have hb := vale_power M (i:=0) (j:=1) (n:=n) (d:=2*n+1) (by omega) (by omega)
  apply vale_use (vale_prim_add (vale_prim_mul (valeK n) ha) hb)
  · intro z _
    unfold valeForm valeC
    ring
  have hk : (valeK n:ℝ) ≤ 1200 := by
    exact_mod_cast (show valeK n ≤ 1200 by unfold valeK;split <;>omega)
  linarith only [mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ) ≤ 16206^n)]

theorem vale_primed (n : ℕ) :
    ValePrim (2*n+1) (valeForm n) (3650*16206^n) :=
  vale_primed_of vale_mixed n
end
end Coverage.Direct
