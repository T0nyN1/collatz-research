import Coverage.PeelDual
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem peel_one_of (D : type_of% @peel_dual) (N : type_of% @meter_halt) (A : type_of% @meter_large)
    {x v g L : ℕ} (p : Meter x v g L) : v%2048≠1 := by
  intro h
  have hv := (A p.least p.side).1
  have hh : FlowAdvance v (1+2^9*3^1*(v/2048)) (2*1) := by
    have he := D (c:=1) (d:=9) (e:=1) (k:=v/2048)
      (by decide) (by decide) (by decide) (by omega)
    rw [show 1+2^9*4^1*(v/2048)=v by norm_num;omega] at he
    exact he
  exact N p (by decide : 0<2*1) hh

theorem peel_one {x v g L : ℕ} (p : Meter x v g L) : v%2048≠1 :=
  peel_one_of peel_dual meter_halt meter_large p

end
end Coverage.Direct
