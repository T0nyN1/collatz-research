import Coverage.AltCompanion
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem alt_gate_of (G : type_of% @peak_gate)
    {x A : ℕ} (ha : 1<A) (ho : A%2=1) (h : AltVia x (A-1))
    (g : AltVia x (3*A+2)) : AltVia x (3*A+1) := by
  have hg : RollHit (3*A+1) A := by
    refine ⟨1,1,?_⟩
    change T (3*A+1)=T A
    unfold T; split_ifs <;> omega
  obtain ⟨s,_,hr⟩ := G ha (by omega)
  rcases hr with he|he
  · exact g.back (hg.trans ⟨s,s,he⟩)
  exact h.back (hg.trans ⟨s,s,he⟩)

theorem alt_gate {x A : ℕ} (ha : 1<A) (ho : A%2=1) (h : AltVia x (A-1))
    (g : AltVia x (3*A+2)) : AltVia x (3*A+1) :=
  alt_gate_of peak_gate ha ho h g

end
end Coverage.Direct
