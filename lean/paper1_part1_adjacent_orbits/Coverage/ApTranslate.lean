import Coverage.ApAdvance
namespace Coverage.Shade
open Collatz InverseBudget FirstMerge
noncomputable section

open Finset Filter Topology

variable {s : ℝ} {f g : ℕ → ℝ}

variable {d x y z q p r k : ℕ}
variable {m i j : ℕ}

theorem guide_mod (ho : Odd m) (he : 3^(r+1) ≡ 1 [MOD m]) (x : ℕ) :
    guide r x ≡ x+1 [MOD m] := by
  apply Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_right.mpr ho).gcd_eq_one
  rw [guide_double]
  exact ((he.mul_right (2*x+1)).add_right 1).trans
    (by rw [show 1*(2*x+1)+1=2*(x+1) by omega])

theorem ap_translate (ho : Odd m) (he : 3^(r+1) ≡ 1 [MOD m]) (k x : ℕ) :
    along r k x ≡ x+k [MOD m] := by
  induction k with
  | zero => rw [along_zero,add_zero]
  | succ k ih =>
    rw [along_succ,←add_assoc]
    exact (guide_mod ho he _).trans (ih.add_right 1)

end
end Coverage.Shade
