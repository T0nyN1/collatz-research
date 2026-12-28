import Coverage.FlankMove
namespace Coverage.Direct
open Collatz InverseBudget InverseOpt InverseBarrier FirstMerge Coverage.Ray Coverage.Mark
noncomputable section

open Coverage.GcdAttack.Trio

theorem border_rebase {x a b c t i : ℕ} (h : Flank x a b t)
    (he : F i b=F i c) (hp : 2<F i b) : Flank x a c t := by
  rcases h with ⟨h,e⟩|⟨h,e⟩
  · have hi : i≤t := by
      by_contra! hh
      obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hh.le
      rw [hq,addF,e] at hp
      have ho : F q 1=1 ∨ F q 1=2 := Coverage.one_small q
      omega
    obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le hi
    rw [hq,addF,he] at e
    exact Or.inl ⟨h,by rw [hq,addF];exact e⟩
  exact Or.inr ⟨h.trans ⟨i,i,he⟩,e⟩

end
end Coverage.Direct
