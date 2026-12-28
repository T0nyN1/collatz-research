import Coverage.RecutFirst
import Coverage.RecutSecond
import Coverage.RecutLower
import Coverage.RecutHigher
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem recut_avoid_of (L : type_of% @recut_lower) (H : type_of% @recut_higher) (A : type_of% @recut_first) (B : type_of% @recut_second)
    {x J s d : ℕ} (r : Recut x J s d) :
    d%32≠23 ∧ (3^s*d)%256≠43 := by
  have hs : 1≤s := le_trans (by decide) r.size
  constructor
  · intro h
    obtain ⟨a,b⟩ := L h
    have := A r (by decide : 0<1) hs a b
    omega
  intro h
  have he : 3*(3^(s-1)*d)=3^s*d := by
    rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel hs]
  obtain ⟨a,b⟩ := H (show (3*(3^(s-1)*d))%256=43 by rw [he,h])
  rw [he] at a b
  have := B r (by decide : 0<1) hs a b
  omega

theorem recut_avoid {x J s d : ℕ} (r : Recut x J s d) :
    d%32≠23 ∧ (3^s*d)%256≠43 :=
  recut_avoid_of recut_lower recut_higher recut_first recut_second r

end
end Coverage.Direct
