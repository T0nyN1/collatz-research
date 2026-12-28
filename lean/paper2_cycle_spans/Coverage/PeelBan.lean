import Coverage.PeelOne
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem peel_ban_of (B : type_of% @peel_one) (M : type_of% @meter_long)
    {x v g L : ℕ} (p : Meter x v g L) : v%1024≠1 := by
  intro h
  have hn := B p
  apply M p (by decide : 5≤5) (show (v/1024)%2=1 by omega)
  norm_num
  omega

theorem peel_ban {x v g L : ℕ} (p : Meter x v g L) : v%1024≠1 :=
  peel_ban_of peel_one meter_long p

end
end Coverage.Direct
