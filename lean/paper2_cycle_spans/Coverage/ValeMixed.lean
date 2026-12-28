import Coverage.ValeX
import Coverage.ValeZ
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

theorem vale_cross {z : ℝ} (hz : 0 < z) :
    valeX z*valeZ z = 58800+24*valeZ z := by
  unfold valeX valeZ valeU
  field_simp
  ring

theorem vale_mixed_of (X : type_of% @vale_x) (Z : type_of% @vale_z)
    {d i j : ℕ} (hi : i ≤ d) (hj : 2*j ≤ d+1) :
    ValePrim d (fun z => valeX z^i*valeZ z^j) (48^i*2450^j) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using X hi
    | succ j =>
      apply vale_use (Z (j:=j) (d:=d) (by omega))
      · intro z _; simp
      positivity
  | succ i ih =>
    cases j with
    | zero => simpa using X hi
    | succ j =>
      have h1 := ih (j:=j) (by omega) (by omega)
      have h2 := ih (j:=j+1) (by omega) hj
      apply vale_use (vale_prim_add (vale_prim_mul 58800 h1) (vale_prim_mul 24 h2))
      · intro z hz
        push_cast
        linear_combination (valeX z^i * valeZ z^j) * vale_cross hz
      push_cast
      exact le_of_eq (by ring)

theorem vale_mixed {d i j : ℕ} (hi : i ≤ d) (hj : 2*j ≤ d+1) :
    ValePrim d (fun z => valeX z^i*valeZ z^j) (48^i*2450^j) :=
  vale_mixed_of vale_x vale_z hi hj
end
end Coverage.Direct
