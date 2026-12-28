import Coverage.PeelCut
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem peel_dual_of (P : type_of% @peel_step)
    {c d e k : ℕ} (hc : F d c=1 ∨ F d c=2)
    (hh : F d (9*c+2)=1 ∨ F d (9*c+2)=2) (he : 0<e) (hk : 0<k) :
    FlowAdvance (c+2^d*4^e*k) (c+2^d*3^e*k) (2*e) := by
  refine Or.inl ⟨⟨d,?_⟩,⟨d,P hc he hk⟩⟩
  rw [show 9*(c+2^d*4^e*k)+2=9*c+2+2^d*4^e*(9*k) by ring,
      show 9*(c+2^d*3^e*k)+2=9*c+2+2^d*3^e*(9*k) by ring]
  exact P hh he (show 0<9*k by omega)

theorem peel_dual {c d e k : ℕ} (hc : F d c=1 ∨ F d c=2)
    (hh : F d (9*c+2)=1 ∨ F d (9*c+2)=2) (he : 0<e) (hk : 0<k) :
    FlowAdvance (c+2^d*4^e*k) (c+2^d*3^e*k) (2*e) :=
  peel_dual_of peel_step hc hh he hk

end
end Coverage.Direct
