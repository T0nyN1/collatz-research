import Coverage.FlankFar
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem flank_back {x a b t n c d : ℕ} (h : Flank x a b t)
    (ha : F n c=a) (hb : F n d=b) : Flank x c d (n+t) := by
  rcases h with ⟨h,e⟩|⟨h,e⟩
  · exact Or.inl ⟨h.trans ⟨0,n,ha.symm⟩,by rw [addF,hb,e]⟩
  exact Or.inr ⟨h.trans ⟨0,n,hb.symm⟩,by rw [addF,ha,e]⟩

end
end Coverage.Direct
