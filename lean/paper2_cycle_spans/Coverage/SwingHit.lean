import Coverage.SwingFilter
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem swing_hit_of (S : type_of% @swing_filter) (J : type_of% @RollHit.trans)
    {x m D u q j : ℕ} (hx : 3*m≤x) (h : SevenData m D u q j)
    (hg : RollHit x (9*m+2)) (hw : ¬SwingAllowed x (3^(q+1)*j)) :
    ∃ a, 0<a ∧ a<x ∧ ∃ i j, F i x=F j a := by
  have hp : AltVia x (9*m+2) := by
    by_contra hh
    exact hw (S (yard_of_not hx hh) h)
  obtain ⟨a,ha,hb,hc⟩ := hp
  exact ⟨a,ha,hb,J hg hc⟩

theorem swing_hit {x m D u q j : ℕ} (hx : 3*m≤x) (h : SevenData m D u q j)
    (hg : RollHit x (9*m+2)) (hw : ¬SwingAllowed x (3^(q+1)*j)) :
    ∃ a, 0<a ∧ a<x ∧ ∃ i j, F i x=F j a :=
  swing_hit_of swing_filter RollHit.trans hx h hg hw

end
end Coverage.Direct
