import Coverage.SwingResidue
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

def SwingAllowed (x A : ℕ) : Prop :=
  (∀ {r e : ℕ}, TurnEven A r e → e%4=0 ∧ x≤e/4) ∧
  (A%4=1 → (A%8=5 ∧ A%32≠5 ∧ A%64≠45 ∧ A%128≠29) ∧
    ∀ {s v : ℕ}, TurnEven ((3*A+1)/8) s v → v%4=0 ∧ x≤v/4)

theorem swing_filter_of (S : type_of% @swing_first) (P : type_of% @swing_residue) (K : type_of% @swing_second)
    {x m D u q j : ℕ} (b : Yard x m) (h : SevenData m D u q j) :
    SwingAllowed x (3^(q+1)*j) := by
  refine ⟨?_,?_⟩
  · intro r e hr
    obtain ⟨a,c,_⟩ := S b h hr
    exact ⟨a,c⟩
  intro hc
  refine ⟨P b h rfl hc,?_⟩
  intro s v hv
  obtain ⟨a,c,_⟩ := K b h rfl hc hv
  exact ⟨a,c⟩

theorem swing_filter {x m D u q j : ℕ} (b : Yard x m) (h : SevenData m D u q j) :
    SwingAllowed x (3^(q+1)*j) :=
  swing_filter_of swing_first swing_residue swing_second b h

end
end Coverage.Direct
