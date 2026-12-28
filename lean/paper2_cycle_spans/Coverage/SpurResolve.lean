import Coverage.SpurEven
import Coverage.SpurOdd
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section


theorem spur_resolve_of (E : type_of% @spur_even) (D : type_of% @spur_odd)
    {x w b : ℕ} (H : SpurFunds x w) (hw : w%3=0)
    (he : 9*w-5=4*b) (hb : b%4=1) : SpurHit x (9*w-5) := by
  have := H.pos
  have hl : w=16*(w/16)+1 := by omega
  rcases Nat.mod_two_eq_zero_or_one (w/16) with h|h
  · exact D H hl h hw
  exact E H hl h

theorem spur_resolve {x w b : ℕ} (H : SpurFunds x w) (hw : w%3=0)
    (he : 9*w-5=4*b) (hb : b%4=1) : SpurHit x (9*w-5) :=
  spur_resolve_of spur_even spur_odd H hw he hb

end
end Coverage.Direct
