import Coverage.RecutStart
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem recut_land_of (S : type_of% @recut_start) (M : type_of% @flank_move)
    {x J s d : ℕ} (r : Recut x J s d) :
    s≤J ∧ Flank x (3^s*d-1) d (J-s) := by
  have hd := r.core
  have hs := r.size
  obtain ⟨ha,hb⟩ := S (k:=s) (by omega : 2≤d)
  have hp : 27≤3^s*d :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) hs) (show 3≤d by omega)
  exact M r.edge ha hb (by omega) (by omega)

theorem recut_land {x J s d : ℕ} (r : Recut x J s d) :
    s≤J ∧ Flank x (3^s*d-1) d (J-s) :=
  recut_land_of recut_start flank_move r

end
end Coverage.Direct
