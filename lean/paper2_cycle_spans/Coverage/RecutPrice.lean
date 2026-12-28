import Coverage.RecutStart
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem recut_price_of (S : type_of% @recut_start) (B : type_of% @flank_back)
    {x J k z l : ℕ} (m : RecutMin x J) (hz : 2≤z)
    (h : Flank x (3^k*z-1) z l) : J≤k+l := by
  obtain ⟨ha,hb⟩ := S (k:=k) hz
  have hc := B h ha hb
  have hp : 2≤2^k*z := le_trans hz (Nat.le_mul_of_pos_left _ (by positivity))
  apply m (by omega : 0<2^k*z-1)
  rw [Nat.sub_add_cancel (by omega)]
  exact Or.symm hc

theorem recut_price {x J k z l : ℕ} (m : RecutMin x J) (hz : 2≤z)
    (h : Flank x (3^k*z-1) z l) : J≤k+l :=
  recut_price_of recut_start flank_back m hz h

end
end Coverage.Direct
