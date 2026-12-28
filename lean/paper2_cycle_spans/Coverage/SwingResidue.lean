import Coverage.SwingSecond
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem swing_residue_of (P : type_of% @swing_pivot) (S : type_of% @swing_second)
    {x m D u q j : ℕ} (b : Yard x m) (h : SevenData m D u q j)
    {A : ℕ} (he : A=3^(q+1)*j) (hc : A%4=1) :
    A%8=5 ∧ A%32≠5 ∧ A%64≠45 ∧ A%128≠29 := by
  have hh := (P b h he hc).1
  let w := (3*A+1)/8
  have hn : ∀ {s v : ℕ}, TurnEven w s v → v%4=0 := fun hr => (S b h he hc hr).1
  have hw : w%4≠2 := by
    intro h₂
    have := hn (show TurnEven w 0 w from ⟨w+1,by omega,by simp,by simp⟩)
    omega
  have hx : w%8≠1 := by
    intro h₁
    have := hn (show TurnEven w 1 ((3*w+1)/2) from
      ⟨(w+1)/2,by omega,by omega,by omega⟩)
    omega
  have hy : w%16≠11 := by
    intro h₁
    have := hn (show TurnEven w 2 ((9*w+5)/4) from
      ⟨(w+1)/4,by omega,by omega,by omega⟩)
    omega
  unfold w at hw hx hy
  exact ⟨hh,by omega,by omega,by omega⟩

theorem swing_residue {x m D u q j : ℕ} (b : Yard x m) (h : SevenData m D u q j)
    {A : ℕ} (he : A=3^(q+1)*j) (hc : A%4=1) :
    A%8=5 ∧ A%32≠5 ∧ A%64≠45 ∧ A%128≠29 :=
  swing_residue_of swing_pivot swing_second b h he hc

end
end Coverage.Direct
