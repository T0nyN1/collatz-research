import Coverage.YardVisit
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem yard_hit_of (D₁ : type_of% @yard_direct) (V : type_of% @yard_visit)
    {x m D u h k : ℕ} (hx : 3*m≤x) (H : SevenData m D u h k)
    (g : RollHit x (9*m+2)) (C : ¬YardAllowed x D u h k ∨ YardPermit x D u h) :
    ∃ a, 0<a ∧ a<x ∧ ∃ i j, F i x=F j a := by
  have hv : AltVia x (9*m+2) := C.elim (D₁ hx H) (V hx H)
  obtain ⟨a,ha,hb,hh⟩ := hv
  exact ⟨a,ha,hb,g.trans hh⟩

theorem yard_hit {x m D u h k : ℕ} (hx : 3*m≤x) (H : SevenData m D u h k)
    (g : RollHit x (9*m+2)) (C : ¬YardAllowed x D u h k ∨ YardPermit x D u h) :
    ∃ a, 0<a ∧ a<x ∧ ∃ i j, F i x=F j a :=
  yard_hit_of yard_direct yard_visit hx H g C

end
end Coverage.Direct
